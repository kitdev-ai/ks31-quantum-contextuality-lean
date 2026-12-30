"""Stream 1: Bottom-Up Algebraic Lattice & Ring MUS Harvester (R^3 and C^3).

Constructs exact primitive projective ray sets and exact orthogonality graphs over:
  1. Z^3 (norm^2 <= 18, and norm^2 <= 26 pruned by triad degree >= 2)
  2. Z[sqrt(2)]^3
  3. Z[sqrt(3)]^3
  4. Z[phi]^3 (golden ratio / icosahedral H3!)
  5. Z[sqrt(5)]^3
  6. Z[i]^3 (Gaussian integers - C^3)
  7. Z[omega]^3 (Eisenstein integers - C^3)
  8. Z[i, sqrt(2)]^3 (C^3, Penrose 33 superset)
  9. Z[i, sqrt(3)]^3 (C^3)
 10. Z[sqrt(-2)]^3 (C^3)

For every 010-uncolorable lattice, runs high-speed CaDiCaL assumption-core MUS extraction
with randomized ordering, hitting-set diversification, and Destroy-and-Repair LNS
hunting for ANY critical KS subset of size n <= 30!
"""
from __future__ import annotations

import json
import math
import random
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from pysat.solvers import Solver

from .ks_utils import (
    build_adj_list,
    build_adj_masks,
    canonical_edges,
    dpll_refutation_nodes,
    find_triangles,
    graph_stats,
    is_010_colorable,
    is_c4_free,
)


# ---------------------------------------------------------------------------
# Exact Projective Ray Deduplication & Vectorized Exact Orthogonality Graphs
# ---------------------------------------------------------------------------

def _canonical_numeric_key(v_num: np.ndarray, decimals: int = 9) -> Tuple:
    """Canonical projective key for float64 or complex128 3-vector (fast pre-bucketing)."""
    nrm = float(np.linalg.norm(v_num))
    if nrm == 0.0:
        return ()
    u = v_num / nrm
    # Rotate phase/sign so first entry with |c| > 1e-9 is real positive
    for c in u:
        if abs(c) > 1e-9:
            phase = c / abs(c)
            u = u / phase
            break
    if np.iscomplexobj(u):
        return tuple(round(float(x), decimals) for c in u for x in (c.real, c.imag))
    return tuple(round(float(c), decimals) for c in u)


def _dedup_rays_exact(
    raw_vecs: List[Any],
    to_numeric: Callable[[Any], np.ndarray],
    is_collinear_exact: Callable[[Any, Any], bool],
    height_key: Callable[[Any], float],
) -> Tuple[List[Any], np.ndarray]:
    """Deduplicate projective rays keeping lowest-height representative in each exact class."""
    # Sort by height first so simplest representative always wins
    indexed = [(height_key(v), i, v) for i, v in enumerate(raw_vecs)]
    indexed.sort(key=lambda t: t[0])

    buckets: Dict[Tuple, List[Any]] = {}
    unique_exact: List[Any] = []
    unique_num: List[np.ndarray] = []

    for _, _, v in indexed:
        vn = to_numeric(v)
        nrm = float(np.linalg.norm(vn))
        if nrm < 1e-12:
            continue
        key = _canonical_numeric_key(vn, decimals=8)
        # Check exact collinearity in bucket (and guard against rounding boundary via coarse check if needed)
        dup = False
        if key in buckets:
            for existing in buckets[key]:
                if is_collinear_exact(v, existing):
                    dup = True
                    break
        if not dup:
            buckets.setdefault(key, []).append(v)
            unique_exact.append(v)
            unique_num.append(vn / nrm)

    return unique_exact, np.array(unique_num)


def _prune_triad_core(
    n: int,
    edges: List[Tuple[int, int]],
    min_tri_deg: int = 1,
    min_deg: int = 3,
) -> Tuple[List[int], List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """Iteratively prune vertices with degree < min_deg or in < min_tri_deg triangles."""
    active = set(range(n))
    cur_edges = edges
    while True:
        # Remap
        idx_list = sorted(active)
        if not idx_list:
            return [], [], []
        remap = {old: i for i, old in enumerate(idx_list)}
        sub_e = [(remap[u], remap[v]) for u, v in cur_edges if u in active and v in active]
        m_n = len(idx_list)
        adj = build_adj_list(m_n, sub_e)
        tris = find_triangles(m_n, sub_e)
        tri_cnt = [0] * m_n
        for a, b, c in tris:
            tri_cnt[a] += 1
            tri_cnt[b] += 1
            tri_cnt[c] += 1
        keep = {idx_list[i] for i in range(m_n) if len(adj[i]) >= min_deg and tri_cnt[i] >= min_tri_deg}
        if len(keep) == len(active):
            return idx_list, sub_e, tris
        active = keep


# ---------------------------------------------------------------------------
# Exact Lattice Builders (Vectorized int64 Exact Orthogonality!)
# ---------------------------------------------------------------------------

def build_lattice_Z(max_norm_sq: int) -> Tuple[List[Tuple[int, int, int]], List[Tuple[int, int]], bool]:
    bound = int(math.isqrt(max_norm_sq))
    seen: Set[Tuple[int, int, int]] = set()
    rays: List[Tuple[int, int, int]] = []
    for x in range(-bound, bound + 1):
        x2 = x * x
        for y in range(-bound, bound + 1):
            xy2 = x2 + y * y
            if xy2 > max_norm_sq:
                continue
            for z in range(-bound, bound + 1):
                if x == 0 and y == 0 and z == 0:
                    continue
                if xy2 + z * z > max_norm_sq:
                    continue
                g = math.gcd(math.gcd(abs(x), abs(y)), abs(z))
                v = (x // g, y // g, z // g)
                for c in v:
                    if c != 0:
                        if c < 0:
                            v = (-v[0], -v[1], -v[2])
                        break
                if v not in seen:
                    seen.add(v)
                    rays.append(v)
    rays.sort(key=lambda v: (v[0] * v[0] + v[1] * v[1] + v[2] * v[2], v))
    arr = np.array(rays, dtype=np.int64)
    gram = arr @ arr.T
    ii, jj = np.where(np.triu(gram == 0, k=1))
    edges = [(int(i), int(j)) for i, j in zip(ii, jj)]
    return rays, edges, False


def build_lattice_quad_real(
    d: int,
    scalars: List[Tuple[int, int]],
    is_phi: bool = False,
    max_norm_num: float = 16.0,
) -> Tuple[List[Tuple[Tuple[int, int], ...]], List[Tuple[int, int]], bool]:
    """Build primitive rays in Z[sqrt(d)]^3 or Z[phi]^3 with exact integer orthogonality."""
    s_val = (1.0 + math.sqrt(5.0)) / 2.0 if is_phi else math.sqrt(float(d))

    def eval_s(p: Tuple[int, int]) -> float:
        return p[0] + p[1] * s_val

    def mul_q(p1: Tuple[int, int], p2: Tuple[int, int]) -> Tuple[int, int]:
        a1, b1 = p1
        a2, b2 = p2
        if is_phi:
            return (a1 * a2 + b1 * b2, a1 * b2 + b1 * a2 + b1 * b2)
        return (a1 * a2 + d * b1 * b2, a1 * b2 + b1 * a2)

    def is_collinear(u: Tuple, v: Tuple) -> bool:
        for i, j in ((1, 2), (2, 0), (0, 1)):
            p1 = mul_q(u[i], v[j])
            p2 = mul_q(u[j], v[i])
            if p1[0] != p2[0] or p1[1] != p2[1]:
                return False
        return True

    sc_vals = [eval_s(s) for s in scalars]
    raw = []
    for i, sx in enumerate(scalars):
        vx2 = sc_vals[i] ** 2
        if vx2 > max_norm_num + 1e-9:
            continue
        for j, sy in enumerate(scalars):
            vxy2 = vx2 + sc_vals[j] ** 2
            if vxy2 > max_norm_num + 1e-9:
                continue
            for k, sz in enumerate(scalars):
                n2 = vxy2 + sc_vals[k] ** 2
                if n2 < 1e-12 or n2 > max_norm_num + 1e-9:
                    continue
                raw.append((sx, sy, sz))

    def to_num(v: Tuple) -> np.ndarray:
        return np.array([eval_s(v[0]), eval_s(v[1]), eval_s(v[2])], dtype=np.float64)

    def hkey(v: Tuple) -> float:
        return sum(abs(c[0]) + abs(c[1]) * 1.1 for c in v) + 0.01 * float(np.sum(to_num(v) ** 2))

    rays, _ = _dedup_rays_exact(raw, to_num, is_collinear, hkey)

    # Exact int64 vectorized Gram check
    A = np.array([[v[k][0] for k in range(3)] for v in rays], dtype=np.int64)
    B = np.array([[v[k][1] for k in range(3)] for v in rays], dtype=np.int64)
    AA = A @ A.T
    BB = B @ B.T
    AB = A @ B.T
    BA = AB.T
    if is_phi:
        g0 = AA + BB
        g1 = AB + BA + BB
    else:
        g0 = AA + d * BB
        g1 = AB + BA
    orth = (g0 == 0) & (g1 == 0)
    ii, jj = np.where(np.triu(orth, k=1))
    edges = [(int(i), int(j)) for i, j in zip(ii, jj)]
    return rays, edges, False


def build_lattice_complex_quad_imag(
    kind: str,  # "gaussian", "eisenstein", "sqrt_neg2"
    scalars: List[Tuple[int, int]],
    max_norm_num: float = 12.0,
) -> Tuple[List[Tuple[Tuple[int, int], ...]], List[Tuple[int, int]], bool]:
    """Build primitive rays in Z[i]^3, Z[omega]^3, or Z[sqrt(-2)]^3 with exact Hermitian orthogonality."""
    if kind == "gaussian":
        gen = 1j
    elif kind == "eisenstein":
        gen = complex(-0.5, math.sqrt(3.0) / 2.0)
    elif kind == "sqrt_neg2":
        gen = complex(0.0, math.sqrt(2.0))
    else:
        raise ValueError(kind)

    def eval_s(p: Tuple[int, int]) -> complex:
        return p[0] + p[1] * gen

    def mul_ring(p1: Tuple[int, int], p2: Tuple[int, int]) -> Tuple[int, int]:
        a1, b1 = p1
        a2, b2 = p2
        if kind == "gaussian":
            return (a1 * a2 - b1 * b2, a1 * b2 + b1 * a2)
        elif kind == "eisenstein":
            # w^2 = -1 - w
            return (a1 * a2 - b1 * b2, a1 * b2 + b1 * a2 - b1 * b2)
        else:  # sqrt(-2): g^2 = -2
            return (a1 * a2 - 2 * b1 * b2, a1 * b2 + b1 * a2)

    def is_collinear(u: Tuple, v: Tuple) -> bool:
        for i, j in ((1, 2), (2, 0), (0, 1)):
            p1 = mul_ring(u[i], v[j])
            p2 = mul_ring(u[j], v[i])
            if p1[0] != p2[0] or p1[1] != p2[1]:
                return False
        return True

    sc_vals = [eval_s(s) for s in scalars]
    sc_n2 = [abs(z) ** 2 for z in sc_vals]
    raw = []
    for i, sx in enumerate(scalars):
        if sc_n2[i] > max_norm_num + 1e-9:
            continue
        for j, sy in enumerate(scalars):
            xy = sc_n2[i] + sc_n2[j]
            if xy > max_norm_num + 1e-9:
                continue
            for k, sz in enumerate(scalars):
                n2 = xy + sc_n2[k]
                if n2 < 1e-12 or n2 > max_norm_num + 1e-9:
                    continue
                raw.append((sx, sy, sz))

    def to_num(v: Tuple) -> np.ndarray:
        return np.array([eval_s(v[0]), eval_s(v[1]), eval_s(v[2])], dtype=np.complex128)

    def hkey(v: Tuple) -> float:
        return sum(abs(c[0]) + abs(c[1]) * 1.1 for c in v) + 0.01 * float(np.sum(np.abs(to_num(v)) ** 2))

    rays, _ = _dedup_rays_exact(raw, to_num, is_collinear, hkey)

    # Vectorized exact Hermitian Gram: u^dagger v == 0
    A = np.array([[v[k][0] for k in range(3)] for v in rays], dtype=np.int64)
    B = np.array([[v[k][1] for k in range(3)] for v in rays], dtype=np.int64)
    AA = A @ A.T
    BB = B @ B.T
    AB = A @ B.T
    BA = AB.T
    if kind == "gaussian":
        # conj(a1 + b1*i)(a2 + b2*i) = (a1*a2 + b1*b2) + i*(a1*b2 - b1*a2)
        g0 = AA + BB
        g1 = AB - BA
    elif kind == "eisenstein":
        # conj(a1 + b1*w)(a2 + b2*w) = (a1*a2 - b1*a2 + b1*b2) + w*(a1*b2 - b1*a2)
        g0 = AA - BA + BB
        g1 = AB - BA
    else:  # sqrt(-2): conj(a1 + b1*g)(a2 + b2*g) = (a1*a2 + 2*b1*b2) + g*(a1*b2 - b1*a2)
        g0 = AA + 2 * BB
        g1 = AB - BA

    orth = (g0 == 0) & (g1 == 0)
    ii, jj = np.where(np.triu(orth, k=1))
    edges = [(int(i), int(j)) for i, j in zip(ii, jj)]
    return rays, edges, True


def build_lattice_complex_quad_real(
    d: int,
    scalars: List[Tuple[int, int, int, int]],  # (a, b, c, e) = (a + b*sqrt(d)) + i*(c + e*sqrt(d))
    max_norm_num: float = 10.0,
) -> Tuple[List[Tuple[Tuple[int, int, int, int], ...]], List[Tuple[int, int]], bool]:
    """Build primitive rays in Z[i, sqrt(d)]^3 with exact 4-component Hermitian orthogonality."""
    sd = math.sqrt(float(d))

    def eval_s(p: Tuple[int, int, int, int]) -> complex:
        return complex(p[0] + p[1] * sd, p[2] + p[3] * sd)

    def mul_r(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        a1, b1, c1, e1 = p1
        a2, b2, c2, e2 = p2
        # Real part: (a1+b1 sd)(a2+b2 sd) - (c1+e1 sd)(c2+e2 sd)
        ra = (a1 * a2 + d * b1 * b2) - (c1 * c2 + d * e1 * e2)
        rb = (a1 * b2 + b1 * a2) - (c1 * e2 + e1 * c2)
        # Imag part: (a1+b1 sd)(c2+e2 sd) + (c1+e1 sd)(a2+b2 sd)
        ic = (a1 * c2 + d * b1 * e2) + (c1 * a2 + d * e1 * b2)
        ie = (a1 * e2 + b1 * c2) + (c1 * b2 + e1 * a2)
        return (ra, rb, ic, ie)

    def is_collinear(u: Tuple, v: Tuple) -> bool:
        for i, j in ((1, 2), (2, 0), (0, 1)):
            if mul_r(u[i], v[j]) != mul_r(u[j], v[i]):
                return False
        return True

    sc_vals = [eval_s(s) for s in scalars]
    sc_n2 = [abs(z) ** 2 for z in sc_vals]
    raw = []
    for i, sx in enumerate(scalars):
        if sc_n2[i] > max_norm_num + 1e-9:
            continue
        for j, sy in enumerate(scalars):
            xy = sc_n2[i] + sc_n2[j]
            if xy > max_norm_num + 1e-9:
                continue
            for k, sz in enumerate(scalars):
                n2 = xy + sc_n2[k]
                if n2 < 1e-12 or n2 > max_norm_num + 1e-9:
                    continue
                raw.append((sx, sy, sz))

    def to_num(v: Tuple) -> np.ndarray:
        return np.array([eval_s(v[0]), eval_s(v[1]), eval_s(v[2])], dtype=np.complex128)

    def hkey(v: Tuple) -> float:
        return sum(abs(c[0]) + abs(c[1]) * 1.1 + abs(c[2]) * 1.05 + abs(c[3]) * 1.15 for c in v)

    rays, _ = _dedup_rays_exact(raw, to_num, is_collinear, hkey)

    A = np.array([[v[k][0] for k in range(3)] for v in rays], dtype=np.int64)
    B = np.array([[v[k][1] for k in range(3)] for v in rays], dtype=np.int64)
    C = np.array([[v[k][2] for k in range(3)] for v in rays], dtype=np.int64)
    E = np.array([[v[k][3] for k in range(3)] for v in rays], dtype=np.int64)

    # conj((A + B sd) + i(C + E sd)) * ((A' + B' sd) + i(C' + E' sd))
    # Re_a = AA' + d BB' + CC' + d EE'
    # Re_b = AB' + BA' + CE' + EC'
    # Im_c = AC' + d BE' - CA' - d EB'
    # Im_e = AE' + BC' - CB' - EA'
    re_a = (A @ A.T) + d * (B @ B.T) + (C @ C.T) + d * (E @ E.T)
    re_b = (A @ B.T) + (B @ A.T) + (C @ E.T) + (E @ C.T)
    im_c = (A @ C.T) + d * (B @ E.T) - (C @ A.T) - d * (E @ B.T)
    im_e = (A @ E.T) + (B @ C.T) - (C @ B.T) - (E @ A.T)

    orth = (re_a == 0) & (re_b == 0) & (im_c == 0) & (im_e == 0)
    ii, jj = np.where(np.triu(orth, k=1))
    edges = [(int(i), int(j)) for i, j in zip(ii, jj)]
    return rays, edges, True


# ---------------------------------------------------------------------------
# Ultra-Fast CaDiCaL Assumption-Core MUS Extractor + Destroy-and-Repair LNS
# ---------------------------------------------------------------------------

class FastLatticeMUS:
    """Assumption-based SAT MUS minimizer for induced 010-uncolorable vertex subsets."""

    def __init__(self, n: int, edges: List[Tuple[int, int]], triangles: List[Tuple[int, int, int]]):
        self.n = n
        self.edges = edges
        self.triangles = triangles
        self.adj = build_adj_list(n, edges)
        # Variables: 1..n are vertex colors x_i; n+1..2n are vertex selectors s_i
        clauses: List[List[int]] = []
        for u, v in edges:
            clauses.append([-(u + 1), -(v + 1)])
        for a, b, c in triangles:
            clauses.append([a + 1, b + 1, c + 1, -(n + a + 1), -(n + b + 1), -(n + c + 1)])
        self.solver = Solver(name="cadical195", bootstrap_with=clauses)

    def close(self) -> None:
        self.solver.delete()

    def get_unsat_core(self, subset: Sequence[int]) -> Optional[List[int]]:
        """Return an UNSAT core (subset of `subset`) if G[subset] is 010-uncolorable, else None."""
        assumps = [self.n + v + 1 for v in subset]
        if self.solver.solve(assumptions=assumps):
            return None
        core_lits = self.solver.get_core()
        if core_lits is None:
            return list(subset)
        return [lit - self.n - 1 for lit in core_lits]

    def minimize_core(self, initial_core: Sequence[int], rng: random.Random) -> List[int]:
        """Shrink an UNSAT core to an exact vertex-minimal MUS using randomized deletion + core jumps."""
        cur = list(initial_core)
        # Repeatedly extract core in shuffled order first (fast collapse!)
        for _ in range(3):
            rng.shuffle(cur)
            c = self.get_unsat_core(cur)
            if c is None:
                break
            if len(c) < len(cur):
                cur = c
            else:
                break

        # Exact deletion-based MUS minimization with core-skip optimization
        cur_set = set(cur)
        order = list(cur)
        rng.shuffle(order)
        for v in order:
            if v not in cur_set:
                continue
            cand = [x for x in cur_set if x != v]
            c = self.get_unsat_core(cand)
            if c is not None:
                cur_set = set(c)
        return sorted(cur_set)

    def hunt_smallest_mus(
        self,
        num_trials: int = 250,
        lns_rounds: int = 120,
        seed: int = 42,
        target_record: int = 30,
    ) -> Dict[str, Any]:
        rng = random.Random(seed)
        all_v = list(range(self.n))
        init_core = self.get_unsat_core(all_v)
        if init_core is None:
            return {"uncolorable": False, "best_size": None, "best_subset": None, "unique_mus_count": 0}

        best_mus = self.minimize_core(init_core, rng)
        seen_mus: Set[Tuple[int, ...]] = {tuple(best_mus)}
        size_hist: Dict[int, int] = {len(best_mus): 1}

        # Track vertex frequency in found MUSes to drive diversification!
        freq = [0] * self.n
        for v in best_mus:
            freq[v] += 1

        # Phase A: Randomized ordering + taboo hitting-set diversification
        for t in range(num_trials):
            if t % 3 == 0:
                # Full graph, order weighted against high-frequency vertices (put high-freq last so solver avoids them!)
                order = sorted(all_v, key=lambda v: (freq[v] + rng.uniform(0, 3.0)))
            elif t % 3 == 1:
                # Delete 1-3 random vertices from a previously found small core to force a distinct MUS
                drop_k = rng.randint(1, min(3, len(best_mus)))
                dropped = set(rng.sample(best_mus, drop_k))
                order = [v for v in all_v if v not in dropped]
                rng.shuffle(order)
            else:
                # Prefix of low-index (low-norm!) vertices if uncolorable, else full shuffled
                k_pref = rng.randint(max(35, min(self.n, 60)), self.n)
                order = all_v[:k_pref]
                rng.shuffle(order)

            c = self.get_unsat_core(order)
            if c is None:
                continue
            mus = self.minimize_core(c, rng)
            key = tuple(mus)
            if key not in seen_mus:
                seen_mus.add(key)
                size_hist[len(mus)] = size_hist.get(len(mus), 0) + 1
                for v in mus:
                    freq[v] += 1
                if len(mus) < len(best_mus):
                    best_mus = mus
                    print(f"    [NEW BEST MUS] size={len(best_mus)} (trial {t})")

        # Phase B: Destroy-and-Repair LNS around the smallest discovered cores
        small_pool = sorted(seen_mus, key=len)[:12]
        for r in range(lns_rounds):
            base = list(rng.choice(small_pool))
            # Drop 1-4 vertices from base, allow base + 1-hop/2-hop neighbors (excluding dropped)
            drop_k = rng.randint(1, min(4, len(base)))
            dropped = set(rng.sample(base, drop_k))
            base_keep = [v for v in base if v not in dropped]
            # Build 1-hop neighborhood of base_keep
            nbrs: Set[int] = set(base_keep)
            for u in base_keep:
                for w in self.adj[u]:
                    if w not in dropped:
                        nbrs.add(w)
            cand = list(nbrs)
            rng.shuffle(cand)
            c = self.get_unsat_core(cand)
            if c is None:
                # Expand to 2-hop
                nbrs2 = set(nbrs)
                for u in list(nbrs):
                    for w in self.adj[u]:
                        if w not in dropped:
                            nbrs2.add(w)
                cand = list(nbrs2)
                rng.shuffle(cand)
                c = self.get_unsat_core(cand)
            if c is None:
                continue
            mus = self.minimize_core(c, rng)
            key = tuple(mus)
            if key not in seen_mus:
                seen_mus.add(key)
                size_hist[len(mus)] = size_hist.get(len(mus), 0) + 1
                if len(mus) < len(best_mus):
                    best_mus = mus
                    print(f"    [LNS NEW BEST MUS] size={len(best_mus)} (round {r})")
                if len(mus) <= len(small_pool[-1]) + 2:
                    small_pool.append(key)
                    small_pool = sorted(set(small_pool), key=len)[:12]

        return {
            "uncolorable": True,
            "best_size": len(best_mus),
            "best_subset": best_mus,
            "unique_mus_count": len(seen_mus),
            "size_histogram": dict(sorted(size_hist.items())),
            "beats_31": len(best_mus) <= target_record,
        }


def run_stream1() -> Dict[str, Any]:
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Scalar sets for quadratic / complex rings
    sc_quad_small = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-1, 0, 1)]
    sc_quad_s2 = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if abs(a) + abs(b) <= 2]
    sc_quad_phi = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if abs(a) + abs(b) <= 3]
    sc_gauss = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if a * a + b * b <= 5]
    sc_eisen = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if a * a - a * b + b * b <= 4]
    sc_sneg2 = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if a * a + 2 * b * b <= 6]

    # Z[i, sqrt(d)]: {0, +-1, +-i, +-sqrt(d), +-i*sqrt(d), +-1+-i, +-2, +-2i}
    sc_iq_s2 = [
        (0, 0, 0, 0),
        (1, 0, 0, 0), (-1, 0, 0, 0),
        (0, 1, 0, 0), (0, -1, 0, 0),
        (0, 0, 1, 0), (0, 0, -1, 0),
        (0, 0, 0, 1), (0, 0, 0, -1),
        (1, 0, 1, 0), (1, 0, -1, 0), (-1, 0, 1, 0), (-1, 0, -1, 0),
        (2, 0, 0, 0), (-2, 0, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
    ]
    sc_iq_s3 = sc_iq_s2[:]  # same template for d=3

    lattice_specs = [
        ("1a_Z3_norm18", lambda: build_lattice_Z(18), 1, 600, 250, False),
        ("1b_Z3_norm26_core", lambda: build_lattice_Z(26), 1, 600, 250, False),
        ("2_Z_sqrt2", lambda: build_lattice_quad_real(2, sc_quad_s2, is_phi=False, max_norm_num=12.0), 1, 500, 200, True),
        ("3_Z_sqrt3", lambda: build_lattice_quad_real(3, sc_quad_small, is_phi=False, max_norm_num=14.0), 1, 500, 200, True),
        ("4_Z_phi_icosahedral", lambda: build_lattice_quad_real(5, sc_quad_phi, is_phi=True, max_norm_num=14.0), 1, 500, 200, True),
        ("5_Z_sqrt5", lambda: build_lattice_quad_real(5, sc_quad_small, is_phi=False, max_norm_num=16.0), 1, 400, 150, True),
        ("6_Z_i_Gaussian_C3", lambda: build_lattice_complex_quad_imag("gaussian", sc_gauss, max_norm_num=9.0), 1, 500, 200, True),
        ("7_Z_omega_Eisenstein_C3", lambda: build_lattice_complex_quad_imag("eisenstein", sc_eisen, max_norm_num=9.0), 1, 500, 200, True),
        ("8a_Z_i_sqrt2_C3", lambda: build_lattice_complex_quad_real(2, sc_iq_s2, max_norm_num=6.5), 1, 500, 200, True),
        ("8b_Z_i_sqrt3_C3", lambda: build_lattice_complex_quad_real(3, sc_iq_s3, max_norm_num=7.5), 1, 400, 150, True),
        ("9_Z_sqrt_neg2_C3", lambda: build_lattice_complex_quad_imag("sqrt_neg2", sc_sneg2, max_norm_num=9.0), 1, 400, 150, True),
    ]

    def _is_pure_int_norm56(ray: Any) -> bool:
        """Detect rays belonging to Z^3 with norm^2 in {5, 6} (the CK31/Schuette33 integer shadow)."""
        if isinstance(ray[0], int):
            n2 = ray[0] * ray[0] + ray[1] * ray[1] + ray[2] * ray[2]
            return n2 in (5, 6)
        # Tuple entries: (a, b) or (a, b, c, e) — pure integer iff all non-0 slots are 0
        if all(all(c == 0 for c in comp[1:]) for comp in ray):
            ints = [comp[0] for comp in ray]
            g = math.gcd(math.gcd(abs(ints[0]), abs(ints[1])), abs(ints[2]))
            if g > 0:
                ints = [x // g for x in ints]
            n2 = ints[0] ** 2 + ints[1] ** 2 + ints[2] ** 2
            return n2 in (5, 6)
        return False

    all_results: Dict[str, Any] = {}
    record_hits: List[Dict[str, Any]] = []

    for name, builder, min_tri_deg, n_trials, n_lns, run_no_ck31_shadow in lattice_specs:
        t0 = time.perf_counter()
        rays, edges, is_complex = builder()
        t_build = time.perf_counter() - t0
        n_raw = len(rays)
        m_raw = len(edges)

        # Prune to triad core
        kept_idx, core_edges, core_tris = _prune_triad_core(n_raw, edges, min_tri_deg=min_tri_deg, min_deg=3)
        n_core = len(kept_idx)
        m_core = len(core_edges)
        t_core = len(core_tris)

        print(f"\n=== STREAM 1 LATTICE: {name} ({'C^3' if is_complex else 'R^3'}) ===")
        print(f"  Raw: n={n_raw}, |E|={m_raw} ({t_build:.2f}s) -> Pruned core (tri>={min_tri_deg}, deg>=3): n={n_core}, |E|={m_core}, |T|={t_core}")

        t1 = time.perf_counter()
        if n_core == 0 or t_core == 0:
            mus_res = {"uncolorable": False, "best_size": None, "best_subset": None, "unique_mus_count": 0, "size_histogram": {}, "beats_31": False}
        else:
            mus_engine = FastLatticeMUS(n_core, core_edges, core_tris)
            try:
                mus_res = mus_engine.hunt_smallest_mus(num_trials=n_trials, lns_rounds=n_lns, seed=42)
            finally:
                mus_engine.close()
        t_mus = time.perf_counter() - t1

        # Also run a non-CK31-shadow pass (drop Z^3 norm^2 in {5,6} rays) to force genuinely irrational/complex KS cores!
        no_shadow_best = None
        no_shadow_stats = None
        if run_no_ck31_shadow and n_core > 0:
            non_shadow_raw = [i for i in range(n_raw) if not _is_pure_int_norm56(rays[i])]
            ns_set = set(non_shadow_raw)
            ns_rmap = {old: i for i, old in enumerate(non_shadow_raw)}
            ns_edges = [(ns_rmap[u], ns_rmap[v]) for u, v in edges if u in ns_set and v in ns_set]
            ns_kept, ns_ce, ns_ct = _prune_triad_core(len(non_shadow_raw), ns_edges, min_tri_deg=1, min_deg=3)
            if len(ns_kept) > 0 and len(ns_ct) > 0:
                ns_engine = FastLatticeMUS(len(ns_kept), ns_ce, ns_ct)
                try:
                    ns_res = ns_engine.hunt_smallest_mus(num_trials=n_trials, lns_rounds=n_lns, seed=137)
                finally:
                    ns_engine.close()
                if ns_res["uncolorable"] and ns_res["best_subset"] is not None:
                    no_shadow_best = ns_res["best_size"]
                    sub_ns = ns_res["best_subset"]
                    sub_ns_set = set(sub_ns)
                    rm_ns = {old: i for i, old in enumerate(sub_ns)}
                    sub_ns_e = canonical_edges([(rm_ns[u], rm_ns[v]) for u, v in ns_ce if u in sub_ns_set and v in sub_ns_set])
                    no_shadow_stats = graph_stats(len(sub_ns), sub_ns_e)
                    print(
                        f"  [NON-Z3-SHADOW] core_n={len(ns_kept)} -> UNCOLORABLE! Best genuinely non-CK31 MUS: "
                        f"n={no_shadow_best}, |E|={no_shadow_stats['m']}, |T|={no_shadow_stats['num_triangles']}, "
                        f"unique_MUS={ns_res['unique_mus_count']}"
                    )
                    if no_shadow_best <= 30:
                        print(f"  *** RECORD BREAKER HIT (NON-Z3-SHADOW): n={no_shadow_best} <= 30 in {name}!! ***")
                        hit_rec = {
                            "lattice": name + "_no_z3_shadow",
                            "space": "C^3" if is_complex else "R^3",
                            "n": no_shadow_best,
                            "edges": sub_ns_e,
                            "stats": no_shadow_stats,
                            "exact_rays": [str(rays[non_shadow_raw[ns_kept[v]]]) for v in sub_ns],
                        }
                        record_hits.append(hit_rec)
                        with open(out_dir / f"RECORD_HIT_{name}_noshadow_n{no_shadow_best}.json", "w") as hf:
                            json.dump(hit_rec, hf, indent=2)
                else:
                    print(f"  [NON-Z3-SHADOW] core_n={len(ns_kept)} -> 010-COLORABLE without Z^3 norm 5,6 rays!")

        best_rays_exact = None
        best_graph_stats = None
        best_dpll = None
        if mus_res["uncolorable"] and mus_res["best_subset"] is not None:
            sub = mus_res["best_subset"]
            sub_set = set(sub)
            rmap = {old: i for i, old in enumerate(sub)}
            sub_edges = canonical_edges([(rmap[u], rmap[v]) for u, v in core_edges if u in sub_set and v in sub_set])
            best_graph_stats = graph_stats(len(sub), sub_edges)
            sat_chk, _ = is_010_colorable(len(sub), sub_edges)
            assert not sat_chk, "Verification failed: MUS subset was colorable!"
            best_dpll = dpll_refutation_nodes(len(sub), sub_edges)
            best_rays_exact = [str(rays[kept_idx[v]]) for v in sub]

            print(
                f"  UNCOLORABLE! Best MUS n={mus_res['best_size']}, |E|={best_graph_stats['m']}, "
                f"|T|={best_graph_stats['num_triangles']}, C4_free={best_graph_stats['c4_free']}, "
                f"biconn={best_graph_stats['biconnected']}, DPLL={best_dpll}, "
                f"unique_MUS={mus_res['unique_mus_count']} ({t_mus:.2f}s)"
            )
            print(f"  Size histogram: {dict(list(mus_res['size_histogram'].items())[:12])} ...")

            if mus_res["best_size"] <= 30:
                print(f"  *** RECORD BREAKER HIT: n={mus_res['best_size']} <= 30 in {name}!! ***")
                hit_rec = {
                    "lattice": name,
                    "space": "C^3" if is_complex else "R^3",
                    "n": mus_res["best_size"],
                    "edges": sub_edges,
                    "stats": best_graph_stats,
                    "dpll_nodes": best_dpll,
                    "exact_rays": best_rays_exact,
                }
                record_hits.append(hit_rec)
                with open(out_dir / f"RECORD_HIT_{name}_n{mus_res['best_size']}.json", "w") as hf:
                    json.dump(hit_rec, hf, indent=2)
        else:
            print(f"  010-COLORABLE (no KS core at this height; {t_mus:.2f}s)")

        all_results[name] = {
            "space": "C^3" if is_complex else "R^3",
            "raw_n": n_raw,
            "raw_edges": m_raw,
            "core_n": n_core,
            "core_edges": m_core,
            "core_triangles": t_core,
            "build_time_s": round(t_build, 3),
            "mus_time_s": round(t_mus, 3),
            "uncolorable": mus_res["uncolorable"],
            "best_mus_size": mus_res["best_size"],
            "non_z3_shadow_best_mus_size": no_shadow_best,
            "non_z3_shadow_stats": no_shadow_stats,
            "unique_mus_count": mus_res["unique_mus_count"],
            "size_histogram": mus_res.get("size_histogram", {}),
            "best_graph_stats": best_graph_stats,
            "best_dpll_nodes": best_dpll,
            "best_rays_sample": best_rays_exact[:8] if best_rays_exact else None,
            "beats_31": mus_res.get("beats_31", False) or (no_shadow_best is not None and no_shadow_best <= 30),
        }

    summary = {"record_hits_le_30": len(record_hits), "lattices": all_results}
    with open(out_dir / "stream1_lattice_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\n>>> STREAM 1 COMPLETE: {len(record_hits)} record hits (n <= 30) across {len(lattice_specs)} lattices <<<")
    return summary


if __name__ == "__main__":
    run_stream1()
