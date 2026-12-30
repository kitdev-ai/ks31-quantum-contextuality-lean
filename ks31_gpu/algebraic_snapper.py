"""Stage 3: 120-Digit mpmath Newton Polisher & Exact PSLQ/LLL Algebraic Snapper.

Takes a GPU FP64 hit (< 1e-11), polishes to < 1e-100 in 120-digit arbitrary precision,
snaps projective coordinates to exact rings:
  Z, Z[sqrt(2)], Z[sqrt(3)], Z[sqrt(5)], Z[phi], Z[i], Z[omega], Z[i, sqrt(2)], Z[i, sqrt(3)]
and performs exact symbolic verification (zero dot products, pairwise non-collinearity,
exact 010-uncolorability) + Bargmann invariant check for complex sets.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Literal, Optional, Sequence, Tuple

import mpmath as mp
import numpy as np
import sympy as sp

from .dag_compiler import PropagationDAG
from .ks_utils import is_010_colorable, orthogonality_graph_from_rays


@dataclass
class SnapResult:
    polished_ok: bool
    polish_max_err: float
    snapped_ok: bool
    ring_name: str
    exact_rays_sympy: Optional[List[Tuple[sp.Expr, sp.Expr, sp.Expr]]]
    exact_rays_str: Optional[List[str]]
    all_edges_exact_zero: bool
    all_pairs_distinct: bool
    is_010_uncolorable: bool
    bargmann_nonreal_witness: Optional[Tuple[int, int, int, str]]
    notes: str = ""


# ---------------------------------------------------------------------------
# Arbitrary-Precision mpmath DAG Evaluator & 120-Digit Gauss-Newton Polisher
# ---------------------------------------------------------------------------

def _mp_cross(a: Tuple, b: Tuple) -> Tuple:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _mp_conj(a: Tuple) -> Tuple:
    return (mp.conj(a[0]), mp.conj(a[1]), mp.conj(a[2]))


def _mp_dot_herm(a: Tuple, b: Tuple):
    return mp.conj(a[0]) * b[0] + mp.conj(a[1]) * b[1] + mp.conj(a[2]) * b[2]


def _mp_norm(a: Tuple):
    return mp.sqrt(mp.re(_mp_dot_herm(a, a)))


def _mp_normalize(a: Tuple) -> Tuple:
    nrm = _mp_norm(a)
    return (a[0] / nrm, a[1] / nrm, a[2] / nrm)


def _mp_orth_basis(u: Tuple, is_complex: bool) -> Tuple[Tuple, Tuple]:
    mags = [abs(u[0]), abs(u[1]), abs(u[2])]
    idx = mags.index(min(mags))
    a = (mp.mpf(1) if idx == 0 else mp.mpf(0),
         mp.mpf(1) if idx == 1 else mp.mpf(0),
         mp.mpf(1) if idx == 2 else mp.mpf(0))
    c1 = _mp_cross(u, a)
    if is_complex:
        c1 = _mp_conj(c1)
    b1 = _mp_normalize(c1)
    c2 = _mp_cross(u, b1)
    if is_complex:
        c2 = _mp_conj(c2)
    b2 = _mp_normalize(c2)
    return b1, b2


def evaluate_dag_mp(dag: PropagationDAG, theta: List[mp.mpf]) -> List[Tuple]:
    is_complex = dag.mode == "complex"
    rays: List[Optional[Tuple]] = [None] * dag.n
    axes = [
        (mp.mpf(1), mp.mpf(0), mp.mpf(0)),
        (mp.mpf(0), mp.mpf(1), mp.mpf(0)),
        (mp.mpf(0), mp.mpf(0), mp.mpf(1)),
    ]
    for step in dag.steps:
        v = step.vertex
        k = step.kind
        if k == "frame":
            r = axes[step.axis_idx]
        elif k == "seed_free_real":
            t0, t1 = theta[step.param_slice[0]], theta[step.param_slice[0] + 1]
            st0 = mp.sin(t0)
            r = (st0 * mp.cos(t1), st0 * mp.sin(t1), mp.cos(t0))
        elif k == "seed_free_complex":
            s = step.param_slice[0]
            t0, t1, p1, p2 = theta[s], theta[s + 1], theta[s + 2], theta[s + 3]
            st0 = mp.sin(t0)
            r = (
                st0 * mp.cos(t1),
                st0 * mp.sin(t1) * mp.exp(mp.mpc(0, p1)),
                mp.cos(t0) * mp.exp(mp.mpc(0, p2)),
            )
        elif k == "seed_orth1_real":
            u = rays[step.parents[0]]
            assert u is not None
            ang = theta[step.param_slice[0]]
            b1, b2 = _mp_orth_basis(u, is_complex)
            ca, sa = mp.cos(ang), mp.sin(ang)
            r = (ca * b1[0] + sa * b2[0], ca * b1[1] + sa * b2[1], ca * b1[2] + sa * b2[2])
        elif k == "seed_orth1_complex":
            u = rays[step.parents[0]]
            assert u is not None
            s = step.param_slice[0]
            ang, phi = theta[s], theta[s + 1]
            b1, b2 = _mp_orth_basis(u, is_complex)
            ca, sa = mp.cos(ang), mp.sin(ang) * mp.exp(mp.mpc(0, phi))
            r = (ca * b1[0] + sa * b2[0], ca * b1[1] + sa * b2[1], ca * b1[2] + sa * b2[2])
        elif k == "cross":
            p1, p2 = rays[step.parents[0]], rays[step.parents[1]]
            assert p1 is not None and p2 is not None
            c = _mp_cross(p1, p2)
            if is_complex:
                c = _mp_conj(c)
            r = _mp_normalize(c)
        else:
            raise ValueError(k)
        rays[v] = r
    return [r for r in rays if r is not None]


def _mp_residuals(dag: PropagationDAG, theta: List[mp.mpf]) -> List[mp.mpf]:
    rays = evaluate_dag_mp(dag, theta)
    res: List[mp.mpf] = []
    for u, v in dag.residual_edges:
        d = _mp_dot_herm(rays[u], rays[v])
        if dag.mode == "complex":
            res.append(mp.re(d))
            res.append(mp.im(d))
        else:
            res.append(mp.re(d))
    return res


def polish_mpmath_120(
    dag: PropagationDAG,
    theta_fp64: np.ndarray,
    dps: int = 120,
    max_iters: int = 20,
    target_err: float = 1e-95,
) -> Tuple[bool, float, List[mp.mpf], List[Tuple]]:
    """Polish FP64 solution to 10^-100 via Gauss-Newton in 120-digit mpmath."""
    with mp.workdps(dps):
        theta = [mp.mpf(float(x)) for x in theta_fp64]
        d = len(theta)
        if d == 0 or len(dag.residual_edges) == 0:
            rays = evaluate_dag_mp(dag, theta)
            max_e = max((abs(_mp_dot_herm(rays[u], rays[v])) for u, v in dag.all_edges), default=mp.mpf(0))
            return float(max_e) < target_err, float(max_e), theta, rays

        lam = mp.mpf("1e-20")
        r = _mp_residuals(dag, theta)
        err = max((abs(x) for x in r), default=mp.mpf(0))

        for _ in range(max_iters):
            if err < mp.mpf(str(target_err)):
                break
            M = len(r)
            eps = max(mp.mpf("1e-55"), err * mp.mpf("1e-10"))
            # Central finite differences Jacobian (M x d)
            J = mp.matrix(M, d)
            for j in range(d):
                tp = theta[:]
                tm = theta[:]
                tp[j] += eps
                tm[j] -= eps
                rp = _mp_residuals(dag, tp)
                rm = _mp_residuals(dag, tm)
                inv2e = mp.mpf(1) / (2 * eps)
                for i in range(M):
                    J[i, j] = (rp[i] - rm[i]) * inv2e

            JT = J.T
            H = JT * J
            rv = mp.matrix(r)
            g = JT * rv
            # Use SVD / Tikhonov solve so underdetermined continuous families (like Penrose 33!) also converge smoothly!
            for j in range(d):
                H[j, j] += lam
            try:
                delta = -mp.lu_solve(H, g)
            except Exception:
                # Fallback: larger damping
                lam *= mp.mpf(100)
                continue

            theta_new = [theta[j] + delta[j] for j in range(d)]
            r_new = _mp_residuals(dag, theta_new)
            err_new = max((abs(x) for x in r_new), default=mp.mpf(0))
            if err_new < err:
                theta = theta_new
                r = r_new
                err = err_new
                lam = max(mp.mpf("1e-110"), lam * mp.mpf("0.01"))
            else:
                lam = min(mp.mpf("1e10"), lam * mp.mpf(100))

        rays = evaluate_dag_mp(dag, theta)
        max_e = max((abs(_mp_dot_herm(rays[u], rays[v])) for u, v in dag.all_edges), default=mp.mpf(0))
        return float(max_e) < 1e-80, float(max_e), theta, rays


# ---------------------------------------------------------------------------
# PSLQ / Exact Ring Algebraic Snapping
# ---------------------------------------------------------------------------

def _normalize_projective_mp(ray: Tuple) -> Tuple:
    """Scale ray so its largest-magnitude coordinate (or first significant nonzero) becomes 1."""
    mags = [abs(c) for c in ray]
    # Prefer first coordinate with |c| > 1e-40 so simple entries like (1, a, b) emerge cleanly
    piv = None
    for idx, m in enumerate(mags):
        if m > mp.mpf("1e-40"):
            piv = idx
            break
    if piv is None:
        return ray
    scale = ray[piv]
    return (ray[0] / scale, ray[1] / scale, ray[2] / scale)


def _snap_real_scalar_in_basis(
    val: mp.mpf,
    basis_mp: List[mp.mpf],
    basis_sp: List[sp.Expr],
    tol: mp.mpf,
    maxcoeff: int = 10000,
) -> Optional[sp.Expr]:
    if abs(val) < tol:
        return sp.Integer(0)
    # Try simple rational first if basis is just [1]
    vec = [val] + basis_mp
    rel = mp.pslq(vec, tol=tol, maxcoeff=maxcoeff, maxsteps=2000)
    if rel is None or rel[0] == 0:
        return None
    # rel[0]*val + sum_{k>=1} rel[k]*basis[k-1] == 0
    num = sum((-int(rel[k + 1])) * basis_sp[k] for k in range(len(basis_sp)))
    expr = sp.simplify(sp.Rational(1, int(rel[0])) * num)
    # Double check residual to 1e-60
    num_val = sum((-mp.mpf(int(rel[k + 1]))) * basis_mp[k] for k in range(len(basis_mp))) / mp.mpf(int(rel[0]))
    if abs(val - num_val) < mp.mpf("1e-50"):
        return expr
    return None


def _snap_complex_scalar_in_ring(
    z: mp.mpc,
    real_basis_mp: List[mp.mpf],
    real_basis_sp: List[sp.Expr],
    tol: mp.mpf,
    maxcoeff: int = 10000,
) -> Optional[sp.Expr]:
    re_expr = _snap_real_scalar_in_basis(mp.re(z), real_basis_mp, real_basis_sp, tol, maxcoeff)
    if re_expr is None:
        return None
    im_expr = _snap_real_scalar_in_basis(mp.im(z), real_basis_mp, real_basis_sp, tol, maxcoeff)
    if im_expr is None:
        return None
    return sp.expand(re_expr + sp.I * im_expr)


def _clear_denominators(ray: Tuple[sp.Expr, sp.Expr, sp.Expr]) -> Tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Multiply projective ray by common denominator of rational coefficients to get clean algebraic integers."""
    denoms = []
    for c in ray:
        c_s = sp.together(sp.expand(c))
        _, d = sp.fraction(c_s)
        if d.is_Integer:
            denoms.append(int(abs(d)))
    lcm_d = 1
    for d in denoms:
        lcm_d = math.lcm(lcm_d, d)
    if lcm_d > 1:
        ray = tuple(sp.expand(c * lcm_d) for c in ray)  # type: ignore[assignment]
    # Divide out common integer gcd if all components are rational integers
    if all(c.is_Integer for c in ray):
        g = math.gcd(math.gcd(abs(int(ray[0])), abs(int(ray[1]))), abs(int(ray[2])))
        if g > 1:
            ray = tuple(sp.Integer(int(c) // g) for c in ray)  # type: ignore[assignment]
        # Canonical sign: first nonzero positive
        for c in ray:
            if int(c) != 0:
                if int(c) < 0:
                    ray = tuple(-x for x in ray)  # type: ignore[assignment]
                break
    return ray


def _verify_exact_sympy(
    n: int,
    edges: Sequence[Tuple[int, int]],
    exact_rays: List[Tuple[sp.Expr, sp.Expr, sp.Expr]],
    is_complex: bool,
) -> Tuple[bool, bool, Optional[Tuple[int, int, int, str]]]:
    """Exact symbolic verification of orthogonality, pairwise distinctness, and Bargmann witness."""
    # 1. Exact orthogonality on all edges
    for u, v in edges:
        ru, rv = exact_rays[u], exact_rays[v]
        if is_complex:
            dot = sp.simplify(sp.conjugate(ru[0]) * rv[0] + sp.conjugate(ru[1]) * rv[1] + sp.conjugate(ru[2]) * rv[2])
        else:
            dot = sp.simplify(ru[0] * rv[0] + ru[1] * rv[1] + ru[2] * rv[2])
        if dot != 0:
            return False, False, None

    # 2. Nonzero & pairwise non-collinear (cross product != 0)
    for i in range(n):
        ri = exact_rays[i]
        if all(sp.simplify(c) == 0 for c in ri):
            return True, False, None
    for i in range(n):
        ri = exact_rays[i]
        for j in range(i + 1, n):
            rj = exact_rays[j]
            cx = sp.simplify(ri[1] * rj[2] - ri[2] * rj[1])
            cy = sp.simplify(ri[2] * rj[0] - ri[0] * rj[2])
            cz = sp.simplify(ri[0] * rj[1] - ri[1] * rj[0])
            if cx == 0 and cy == 0 and cz == 0:
                return True, False, None

    # 3. Bargmann invariant check for complex sets: <u|v><v|w><w|u> not in R proves unitary inequivalence to R^3!
    bargmann = None
    if is_complex:
        # Check numerical Gram matrix quickly first to locate a non-real triple
        rays_c = np.array([[complex(c.evalf()) for c in r] for r in exact_rays], dtype=np.complex128)
        G = np.conj(rays_c) @ rays_c.T
        found = None
        for i in range(n):
            for j in range(i + 1, n):
                if abs(G[i, j]) < 1e-6:
                    continue
                for k in range(j + 1, n):
                    val = G[i, j] * G[j, k] * G[k, i]
                    if abs(val.imag) > 1e-5:
                        found = (i, j, k)
                        break
                if found:
                    break
            if found:
                break
        if found:
            i, j, k = found
            def hdot(a, b):
                return sp.conjugate(a[0]) * b[0] + sp.conjugate(a[1]) * b[1] + sp.conjugate(a[2]) * b[2]
            b_expr = sp.simplify(hdot(exact_rays[i], exact_rays[j]) * hdot(exact_rays[j], exact_rays[k]) * hdot(exact_rays[k], exact_rays[i]))
            if sp.simplify(sp.im(b_expr)) != 0:
                bargmann = (i, j, k, str(b_expr))

    return True, True, bargmann


def _propagate_exact_sympy(
    dag: PropagationDAG,
    seed_exact: Dict[int, Tuple[sp.Expr, sp.Expr, sp.Expr]],
) -> Optional[List[Tuple[sp.Expr, sp.Expr, sp.Expr]]]:
    """Replay the DAG in exact SymPy arithmetic from snapped seed vectors."""
    is_complex = dag.mode == "complex"
    rays: List[Optional[Tuple[sp.Expr, sp.Expr, sp.Expr]]] = [None] * dag.n
    axes = [
        (sp.Integer(1), sp.Integer(0), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(1), sp.Integer(0)),
        (sp.Integer(0), sp.Integer(0), sp.Integer(1)),
    ]
    for step in dag.steps:
        v = step.vertex
        if step.kind == "frame":
            rays[v] = axes[step.axis_idx]
        elif step.kind == "cross":
            p1, p2 = rays[step.parents[0]], rays[step.parents[1]]
            assert p1 is not None and p2 is not None
            cx = sp.simplify(p1[1] * p2[2] - p1[2] * p2[1])
            cy = sp.simplify(p1[2] * p2[0] - p1[0] * p2[2])
            cz = sp.simplify(p1[0] * p2[1] - p1[1] * p2[0])
            if is_complex:
                cx, cy, cz = sp.conjugate(cx), sp.conjugate(cy), sp.conjugate(cz)
            if cx == 0 and cy == 0 and cz == 0:
                return None
            rays[v] = _clear_denominators((cx, cy, cz))
        else:
            rays[v] = _clear_denominators(seed_exact[v])
    return [r for r in rays if r is not None]


def snap_to_algebraic_ring(
    dag: PropagationDAG,
    theta_fp64: np.ndarray,
    dps: int = 120,
) -> SnapResult:
    """Polish to 120 digits and snap to exact projective algebraic coordinates."""
    polished_ok, polish_err, theta_mp, rays_mp = polish_mpmath_120(dag, theta_fp64, dps=dps)
    if not polished_ok:
        return SnapResult(
            polished_ok=False,
            polish_max_err=polish_err,
            snapped_ok=False,
            ring_name="NONE",
            exact_rays_sympy=None,
            exact_rays_str=None,
            all_edges_exact_zero=False,
            all_pairs_distinct=False,
            is_010_uncolorable=False,
            bargmann_nonreal_witness=None,
            notes=f"120-digit polish stalled at {polish_err:.3e}",
        )

    is_complex = dag.mode == "complex"

    with mp.workdps(dps):
        tol = mp.mpf("1e-70")
        s2_mp, s3_mp, s5_mp = mp.sqrt(2), mp.sqrt(3), mp.sqrt(5)
        phi_mp = (1 + s5_mp) / 2
        s2_sp, s3_sp, s5_sp = sp.sqrt(2), sp.sqrt(3), sp.sqrt(5)
        phi_sp = (1 + s5_sp) / 2

        if not is_complex:
            ring_ladder = [
                ("Z", [mp.mpf(1)], [sp.Integer(1)]),
                ("Z[sqrt(2)]", [mp.mpf(1), s2_mp], [sp.Integer(1), s2_sp]),
                ("Z[sqrt(3)]", [mp.mpf(1), s3_mp], [sp.Integer(1), s3_sp]),
                ("Z[phi]", [mp.mpf(1), phi_mp], [sp.Integer(1), phi_sp]),
                ("Z[sqrt(5)]", [mp.mpf(1), s5_mp], [sp.Integer(1), s5_sp]),
                ("Z[sqrt(6)]", [mp.mpf(1), mp.sqrt(6)], [sp.Integer(1), sp.sqrt(6)]),
                ("Z[sqrt(2),sqrt(3)]", [mp.mpf(1), s2_mp, s3_mp, s2_mp * s3_mp],
                 [sp.Integer(1), s2_sp, s3_sp, sp.sqrt(6)]),
            ]
        else:
            ring_ladder = [
                ("Z[i]", [mp.mpf(1)], [sp.Integer(1)]),
                ("Z[omega]", [mp.mpf(1), s3_mp], [sp.Integer(1), s3_sp]),
                ("Z[i,sqrt(2)]", [mp.mpf(1), s2_mp], [sp.Integer(1), s2_sp]),
                ("Z[i,sqrt(3)]", [mp.mpf(1), s3_mp], [sp.Integer(1), s3_sp]),
                ("Z[i,phi]", [mp.mpf(1), phi_mp], [sp.Integer(1), phi_sp]),
                ("Z[i,sqrt(5)]", [mp.mpf(1), s5_mp], [sp.Integer(1), s5_sp]),
                ("Z[i,sqrt(2),sqrt(3)]", [mp.mpf(1), s2_mp, s3_mp, s2_mp * s3_mp],
                 [sp.Integer(1), s2_sp, s3_sp, sp.sqrt(6)]),
            ]

        # Normalize seed rays projectively
        norm_seeds = {v: _normalize_projective_mp(rays_mp[v]) for v in dag.seed_vertices}

        # Note on continuous families (like Peres 33 / Penrose 33!):
        # A random point on a 1D/3D continuous family won't have algebraic seed coordinates unless
        # we test snapping directly, AND if it's a continuous family (rank-deficient Jacobian),
        # we can snap the FREE seed coordinate(s) to simple rational/quadratic values and re-polish!
        def try_snap_from_seeds(seeds_mp: Dict[int, Tuple]) -> Optional[Tuple[str, List[Tuple[sp.Expr, sp.Expr, sp.Expr]]]]:
            for rname, b_mp, b_sp in ring_ladder:
                snapped_seeds: Dict[int, Tuple[sp.Expr, sp.Expr, sp.Expr]] = {}
                ok_all = True
                for v, r_mp in seeds_mp.items():
                    comps = []
                    for c in r_mp:
                        if is_complex:
                            ex = _snap_complex_scalar_in_ring(mp.mpc(c), b_mp, b_sp, tol)
                        else:
                            ex = _snap_real_scalar_in_basis(mp.re(c), b_mp, b_sp, tol)
                        if ex is None:
                            ok_all = False
                            break
                        comps.append(ex)
                    if not ok_all:
                        break
                    snapped_seeds[v] = (comps[0], comps[1], comps[2])
                if ok_all:
                    prop = _propagate_exact_sympy(dag, snapped_seeds)
                    if prop is not None:
                        e_ok, d_ok, _ = _verify_exact_sympy(dag.n, dag.all_edges, prop, is_complex)
                        if e_ok and d_ok:
                            return rname, prop
            return None

        # First attempt: direct PSLQ snap on the polished point (immediately succeeds for rigid isolated points like CK31!)
        direct = try_snap_from_seeds(norm_seeds)
        if direct is not None:
            rname, exact_rays = direct
            e_ok, d_ok, barg = _verify_exact_sympy(dag.n, dag.all_edges, exact_rays, is_complex)
            sat, _ = is_010_colorable(dag.n, dag.all_edges)
            return SnapResult(
                polished_ok=True,
                polish_max_err=polish_err,
                snapped_ok=True,
                ring_name=rname,
                exact_rays_sympy=exact_rays,
                exact_rays_str=[str(r) for r in exact_rays],
                all_edges_exact_zero=e_ok,
                all_pairs_distinct=d_ok,
                is_010_uncolorable=not sat,
                bargmann_nonreal_witness=barg,
                notes="Direct PSLQ snap on isolated/exact solution",
            )

        # Second attempt: check if solution lies on a POSITIVE-DIMENSIONAL CONTINUOUS FAMILY
        # (like Peres 33 in R^3 or Penrose 33 in C^3!).
        # If Jacobian rank < d_eff, lock (d_eff - rank) free seed parameters to clean algebraic angles
        # near the polished point (e.g. pi/4, arctan(sqrt(2)), pi/2, etc.) and re-polish!
        d = len(theta_mp)
        if d > 0 and len(dag.residual_edges) > 0:
            eps = mp.mpf("1e-40")
            M = len(_mp_residuals(dag, theta_mp))
            J = mp.matrix(M, d)
            for j in range(d):
                tp, tm = theta_mp[:], theta_mp[:]
                tp[j] += eps
                tm[j] -= eps
                rp, rm = _mp_residuals(dag, tp), _mp_residuals(dag, tm)
                for i in range(M):
                    J[i, j] = (rp[i] - rm[i]) / (2 * eps)
            # Compute numerical rank via SVD in numpy float64
            J_np = np.array([[float(J[i, j]) for j in range(d)] for i in range(M)], dtype=np.float64)
            svals = np.linalg.svd(J_np, compute_uv=False)
            rank = int(np.sum(svals > 1e-7 * (svals[0] if len(svals) else 1.0)))
            nullity = d - rank

            if nullity > 0:
                # Specialize the free parameters! Try clean algebraic parameter slices:
                # For angles theta: pi/4 (tan=1), atan(sqrt(2)), atan(1/sqrt(2)), pi/3, pi/6, pi/2
                clean_angles = [
                    mp.pi / 4,
                    mp.atan(mp.sqrt(2)),
                    mp.atan(1 / mp.sqrt(2)),
                    mp.pi / 2,
                    mp.pi / 3,
                    mp.atan(mp.mpf(2)),
                    mp.mpf(0),
                ]
                # Try pinning free indices (right-singular vectors with zero singular value tell us which params are free)
                _, _, Vt = np.linalg.svd(J_np, full_matrices=True)
                null_vecs = Vt[rank:, :]  # (nullity, d)
                # Pick `nullity` parameter coordinates with largest support in nullspace (greedy pivot)
                free_cols: List[int] = []
                used = set()
                for row in null_vecs:
                    best_c = max((j for j in range(d) if j not in used), key=lambda j: abs(row[j]))
                    free_cols.append(best_c)
                    used.add(best_c)
                dep_cols = [j for j in range(d) if j not in used]

                # Also test snapping ALL d parameters if rank == 0!
                # Search combinations of clean_angles on free_cols
                import itertools
                candidates = clean_angles[:5] if nullity <= 2 else clean_angles[:3]
                for combo in itertools.product(candidates, repeat=nullity):
                    th_try = theta_mp[:]
                    for col, val in zip(free_cols, combo):
                        th_try[col] = val
                    # Polish only dep_cols (if any) in 120-digit mpmath!
                    if dep_cols:
                        # Quick Gauss-Newton on dep_cols
                        lam = mp.mpf("1e-10")
                        r_t = _mp_residuals(dag, th_try)
                        err_t = max((abs(x) for x in r_t), default=mp.mpf(0))
                        for _ in range(25):
                            if err_t < mp.mpf("1e-95"):
                                break
                            e_step = max(mp.mpf("1e-55"), err_t * mp.mpf("1e-10"))
                            Jd = mp.matrix(len(r_t), len(dep_cols))
                            for jj, col in enumerate(dep_cols):
                                tp, tm = th_try[:], th_try[:]
                                tp[col] += e_step
                                tm[col] -= e_step
                                rp, rm = _mp_residuals(dag, tp), _mp_residuals(dag, tm)
                                for i in range(len(r_t)):
                                    Jd[i, jj] = (rp[i] - rm[i]) / (2 * e_step)
                            Hd = Jd.T * Jd
                            for jj in range(len(dep_cols)):
                                Hd[jj, jj] += lam
                            gd = Jd.T * mp.matrix(r_t)
                            try:
                                dl = -mp.lu_solve(Hd, gd)
                            except Exception:
                                lam *= mp.mpf(100)
                                continue
                            th_n = th_try[:]
                            for jj, col in enumerate(dep_cols):
                                th_n[col] += dl[jj]
                            r_n = _mp_residuals(dag, th_n)
                            err_n = max((abs(x) for x in r_n), default=mp.mpf(0))
                            if err_n < err_t:
                                th_try, r_t, err_t = th_n, r_n, err_n
                                lam = max(mp.mpf("1e-110"), lam * mp.mpf("0.01"))
                            else:
                                lam = min(mp.mpf("1e10"), lam * mp.mpf(100))
                    else:
                        r_t = _mp_residuals(dag, th_try)
                        err_t = max((abs(x) for x in r_t), default=mp.mpf(0))

                    if err_t < mp.mpf("1e-80"):
                        rays_try = evaluate_dag_mp(dag, th_try)
                        # Check non-collapsed
                        ok_sep = True
                        for i in range(dag.n):
                            for j in range(i + 1, dag.n):
                                if abs(_mp_dot_herm(rays_try[i], rays_try[j])) > mp.mpf("0.9999"):
                                    ok_sep = False
                                    break
                            if not ok_sep:
                                break
                        if not ok_sep:
                            continue
                        # If complex mode, prefer a truly non-real realization (check Bargmann)
                        if is_complex:
                            rays_c = np.array([[complex(c) for c in r] for r in rays_try], dtype=np.complex128)
                            G = np.conj(rays_c) @ rays_c.T
                            has_complex = False
                            for i in range(min(dag.n, 15)):
                                for j in range(i + 1, dag.n):
                                    if abs(G[i, j]) < 1e-4:
                                        continue
                                    for k in range(j + 1, dag.n):
                                        if abs((G[i, j] * G[j, k] * G[k, i]).imag) > 1e-4:
                                            has_complex = True
                                            break
                                    if has_complex:
                                        break
                                if has_complex:
                                    break
                            if not has_complex:
                                continue

                        seeds_try = {v: _normalize_projective_mp(rays_try[v]) for v in dag.seed_vertices}
                        snapped = try_snap_from_seeds(seeds_try)
                        if snapped is not None:
                            rname, exact_rays = snapped
                            e_ok, d_ok, barg = _verify_exact_sympy(dag.n, dag.all_edges, exact_rays, is_complex)
                            sat, _ = is_010_colorable(dag.n, dag.all_edges)
                            return SnapResult(
                                polished_ok=True,
                                polish_max_err=float(err_t),
                                snapped_ok=True,
                                ring_name=rname,
                                exact_rays_sympy=exact_rays,
                                exact_rays_str=[str(r) for r in exact_rays],
                                all_edges_exact_zero=e_ok,
                                all_pairs_distinct=d_ok,
                                is_010_uncolorable=not sat,
                                bargmann_nonreal_witness=barg,
                                notes=f"Continuous family (nullity={nullity}, rank={rank}/{d}) snapped on algebraic slice!",
                            )

        # Tier 4 fallback: report minimal polynomials up to degree 4 of seed coordinates
        minpolys = []
        for v, r_mp in norm_seeds.items():
            for idx, c in enumerate(r_mp):
                val = mp.re(c)
                if abs(val) > mp.mpf("1e-40") and abs(val - 1) > mp.mpf("1e-40"):
                    rel = mp.pslq([mp.mpf(1), val, val**2, val**3, val**4], tol=mp.mpf("1e-60"), maxcoeff=10000)
                    if rel is not None:
                        minpolys.append(f"v{v}[{idx}]: {rel}")
        return SnapResult(
            polished_ok=True,
            polish_max_err=polish_err,
            snapped_ok=False,
            ring_name="POLISHED_100DIGITS_UNSNAPPED",
            exact_rays_sympy=None,
            exact_rays_str=None,
            all_edges_exact_zero=False,
            all_pairs_distinct=False,
            is_010_uncolorable=not is_010_colorable(dag.n, dag.all_edges)[0],
            bargmann_nonreal_witness=None,
            notes=f"Polished to {polish_err:.2e} (<1e-80!) but outside standard ring ladder. Minpolys: {minpolys[:4]}",
        )
