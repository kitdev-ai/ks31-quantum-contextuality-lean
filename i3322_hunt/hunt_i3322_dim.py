#!/usr/bin/env python3
"""
I_3322 Local-Dimension Threshold Hunt (d = 2..12) + Exact Rational Projector Snapper.

Convention (Collins-Gisin 2004 / Pal-Vertesi 2010 / Falconi Dec 2026 arXiv:2612.40716):
  I_3322 = -A_1 - 2 B_1 - B_2
           + A_1 (B_1 + B_2 + B_3)
           + A_2 (B_1 + B_2 - B_3)
           + A_3 (B_1 - B_2)
where A_i, B_j are projective {0, 1}-valued measurements (P^2 = P, P^dagger = P).
Classical bound: 0.
Known exact bounds: beta_2 = beta_3 = beta_4 = 1/4 = 0.25 (Falconi Dec 2026),
                    beta_12 > 1/4 + 6e-5, beta_infty ~ 0.250875384514.

Strictly keeps GPU VRAM < 2 GB (typical peak < 0.8 GB).
"""

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import torch
from scipy.optimize import minimize

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")

CA_NP = np.array([-1.0, 0.0, 0.0])
CB_NP = np.array([-2.0, -1.0, 0.0])
M_NP = np.array([
    [1.0,  1.0,  1.0],
    [1.0,  1.0, -1.0],
    [1.0, -1.0,  0.0],
])


def build_bell_torch(A: torch.Tensor, B: torch.Tensor, d: int) -> torch.Tensor:
    """Build full (batch, d^2, d^2) Hermitian I_3322 Bell operator."""
    batch = A.shape[0]
    I_d = torch.eye(d, device=A.device, dtype=A.dtype)
    Bell = (
        -1.0 * torch.einsum("bij,kl->bikjl", A[:, 0], I_d)
        - 2.0 * torch.einsum("ij,bkl->bikjl", I_d, B[:, 0])
        - 1.0 * torch.einsum("ij,bkl->bikjl", I_d, B[:, 1])
    )
    for i in range(3):
        for j in range(3):
            c = M_NP[i, j]
            if c != 0.0:
                Bell = Bell + c * torch.einsum("bij,bkl->bikjl", A[:, i], B[:, j])
    Bell = Bell.reshape(batch, d * d, d * d)
    return 0.5 * (Bell + Bell.transpose(-1, -2).conj())


def batched_seesaw_gpu(
    d: int,
    n_restarts: int,
    chunk: int,
    n_iters: int = 300,
    complex_mode: bool = False,
    seed: int = 0,
    init_Psi: torch.Tensor | None = None,
    init_B: torch.Tensor | None = None,
):
    """Run batched GPU alternating exact-eigensolve seesaw."""
    dtype = torch.complex128 if complex_mode else torch.float64
    cA = torch.tensor(CA_NP, device=DEVICE, dtype=dtype)
    cB = torch.tensor(CB_NP, device=DEVICE, dtype=dtype)
    M = torch.tensor(M_NP, device=DEVICE, dtype=dtype)

    best_val = -1e9
    best_A = None
    best_B = None
    best_Psi = None
    n_above = 0

    done = 0
    chunk_idx = 0
    while done < n_restarts:
        b = min(chunk, n_restarts - done)
        torch.manual_seed(seed + 10007 * chunk_idx)

        if init_Psi is not None and init_B is not None:
            Psi = init_Psi[done:done + b].to(device=DEVICE, dtype=dtype).clone()
            B = init_B[done:done + b].to(device=DEVICE, dtype=dtype).clone()
        else:
            if complex_mode:
                Psi = torch.randn(b, d, d, device=DEVICE, dtype=torch.float64) + \
                      1j * torch.randn(b, d, d, device=DEVICE, dtype=torch.float64)
            else:
                Psi = torch.randn(b, d, d, device=DEVICE, dtype=torch.float64)
            Psi = Psi / torch.linalg.matrix_norm(Psi, keepdim=True)

            B = torch.zeros(b, 3, d, d, device=DEVICE, dtype=dtype)
            for j in range(3):
                if complex_mode:
                    X = torch.randn(b, d, d, device=DEVICE, dtype=torch.float64) + \
                        1j * torch.randn(b, d, d, device=DEVICE, dtype=torch.float64)
                else:
                    X = torch.randn(b, d, d, device=DEVICE, dtype=torch.float64)
                X = 0.5 * (X + X.transpose(-1, -2).conj())
                ev, ec = torch.linalg.eigh(X)
                B[:, j] = torch.einsum("bik,bk,bjk->bij", ec, (ev > 0).to(dtype), ec.conj())

        A = torch.zeros(b, 3, d, d, device=DEVICE, dtype=dtype)
        vals = None

        for _ in range(n_iters):
            rhoA = Psi @ Psi.transpose(-1, -2).conj()
            for i in range(3):
                O_B = M[i, 0] * B[:, 0] + M[i, 1] * B[:, 1] + M[i, 2] * B[:, 2]
                H = cA[i] * rhoA + Psi @ O_B.transpose(-1, -2) @ Psi.transpose(-1, -2).conj()
                H = 0.5 * (H + H.transpose(-1, -2).conj())
                ev, ec = torch.linalg.eigh(H)
                A[:, i] = torch.einsum("bik,bk,bjk->bij", ec, (ev > 0).to(dtype), ec.conj())

            rhoB_T = (Psi.transpose(-1, -2).conj() @ Psi).transpose(-1, -2)
            for j in range(3):
                O_A = M[0, j] * A[:, 0] + M[1, j] * A[:, 1] + M[2, j] * A[:, 2]
                H = cB[j] * rhoB_T + (Psi.transpose(-1, -2).conj() @ O_A @ Psi).transpose(-1, -2)
                H = 0.5 * (H + H.transpose(-1, -2).conj())
                ev, ec = torch.linalg.eigh(H)
                B[:, j] = torch.einsum("bik,bk,bjk->bij", ec, (ev > 0).to(dtype), ec.conj())

            Bell = build_bell_torch(A, B, d)
            ev, ec = torch.linalg.eigh(Bell)
            vals = ev[:, -1].real
            Psi = ec[:, :, -1].reshape(b, d, d)

        n_above += int((vals > 0.25 + 1e-9).sum().item())
        idx = int(vals.argmax().item())
        v = float(vals[idx].item())
        if v > best_val:
            best_val = v
            best_A = A[idx].detach().cpu().numpy()
            best_B = B[idx].detach().cpu().numpy()
            best_Psi = Psi[idx].detach().cpu().numpy()

        done += b
        chunk_idx += 1
        del Psi, A, B, Bell, ev, ec
        torch.cuda.empty_cache()

    return best_val, n_above, best_A, best_B, best_Psi


def build_brickwork_chain(d: int, alphas: np.ndarray, betas: np.ndarray, bl, br):
    """Build exact 2x2 brickwork chain projectors for dimension d."""
    A1 = np.zeros((d, d)); A2 = np.zeros((d, d)); A3 = np.zeros((d, d))
    B1 = np.zeros((d, d)); B2 = np.zeros((d, d)); B3 = np.zeros((d, d))
    n_even = d // 2
    for k in range(n_even):
        i, j = 2 * k, 2 * k + 1
        c, s = math.cos(alphas[k]), math.sin(alphas[k])
        A1[i, i] = c * c; A1[i, j] = c * s; A1[j, i] = c * s; A1[j, j] = s * s
        A2[i, i] = c * c; A2[i, j] = -c * s; A2[j, i] = -c * s; A2[j, j] = s * s
        B3[i, i] = 0.5; B3[i, j] = 0.5; B3[j, i] = 0.5; B3[j, j] = 0.5
    if d % 2 == 1:
        A1[d - 1, d - 1], A2[d - 1, d - 1], B3[d - 1, d - 1] = br

    B1[0, 0], B2[0, 0], A3[0, 0] = bl
    n_odd = (d - 1) // 2
    for k in range(n_odd):
        i, j = 2 * k + 1, 2 * k + 2
        c, s = math.cos(betas[k]), math.sin(betas[k])
        B1[i, i] = c * c; B1[i, j] = c * s; B1[j, i] = c * s; B1[j, j] = s * s
        B2[i, i] = c * c; B2[i, j] = -c * s; B2[j, i] = -c * s; B2[j, j] = s * s
        A3[i, i] = 0.5; A3[i, j] = 0.5; A3[j, i] = 0.5; A3[j, j] = 0.5
    if d % 2 == 0:
        B1[d - 1, d - 1], B2[d - 1, d - 1], A3[d - 1, d - 1] = br

    H_eff = (
        np.diag(-np.diag(A1) - 2.0 * np.diag(B1) - np.diag(B2))
        + A1 * (B1 + B2 + B3)
        + A2 * (B1 + B2 - B3)
        + A3 * (B1 - B2)
    )
    return H_eff, np.stack([A1, A2, A3]), np.stack([B1, B2, B3])


def optimize_brickwork_chain(d: int):
    """Optimize 1D brickwork chain angles across key boundary conditions."""
    n_even = d // 2
    n_odd = (d - 1) // 2
    best_val = -1e9
    best_tuple = None
    bdrys = [
        ((0, 1, 0), (0, 0, 0)),
        ((0, 1, 0), (1, 1, 1)),
        ((0, 1, 0), (1, 1, 0)),
        ((0, 0, 0), (0, 1, 0)),
        ((0, 0, 0), (1, 0, 1)),
        ((1, 0, 1), (0, 0, 0)),
    ]
    for bl, br in bdrys:
        def neg_ev(x):
            H, _, _ = build_brickwork_chain(d, x[:n_even], x[n_even:], bl, br)
            return -float(np.linalg.eigvalsh(H)[-1])

        for ia, ib in [(0.25, 1.32), (1.32, 0.25)]:
            x0 = np.concatenate([np.full(n_even, ia), np.full(n_odd, ib)])
            res = minimize(neg_ev, x0, method="BFGS", options={"gtol": 1e-12, "maxiter": 400})
            val = -float(res.fun)
            if val > best_val:
                best_val = val
                H, A, B = build_brickwork_chain(d, res.x[:n_even], res.x[n_even:], bl, br)
                ev, ec = np.linalg.eigh(H)
                s_vec = ec[:, -1]
                best_tuple = (val, res.x[:n_even].copy(), res.x[n_even:].copy(), bl, br, A, B, s_vec)
    return best_tuple


def riemannian_lbfgs_escape(d: int, A_init: np.ndarray, B_init: np.ndarray,
                            complex_mode: bool = False, noise: float = 0.05,
                            n_starts: int = 8, max_iter: int = 150, seed: int = 0):
    """Unconstrained Grassmannian/Stiefel L-BFGS escape from a seed (e.g. chain) on CPU/GPU."""
    dtype = torch.complex128 if complex_mode else torch.float64
    rA = [int(round(np.trace(A_init[i]).real)) for i in range(3)]
    rB = [int(round(np.trace(B_init[j]).real)) for j in range(3)]

    def basis_from_P(P, r):
        ev, ec = np.linalg.eigh(P)
        return ec[:, -r:]

    U0 = [basis_from_P(A_init[i], rA[i]) for i in range(3)]
    V0 = [basis_from_P(B_init[j], rB[j]) for j in range(3)]

    best_val = -1e9
    rng = np.random.default_rng(seed)
    for k in range(n_starts):
        scale = 0.0 if k == 0 else noise * (0.25 + 0.75 * k / max(1, n_starts - 1))
        Xs = []
        for u in U0:
            pert = rng.standard_normal(u.shape) + (1j * rng.standard_normal(u.shape) if complex_mode else 0.0)
            t = torch.tensor(u + scale * pert, device=DEVICE, dtype=dtype, requires_grad=True)
            Xs.append(t)
        Ys = []
        for v in V0:
            pert = rng.standard_normal(v.shape) + (1j * rng.standard_normal(v.shape) if complex_mode else 0.0)
            t = torch.tensor(v + scale * pert, device=DEVICE, dtype=dtype, requires_grad=True)
            Ys.append(t)

        opt = torch.optim.LBFGS(Xs + Ys, lr=0.5, max_iter=max_iter, line_search_fn="strong_wolfe",
                                tolerance_grad=1e-12, tolerance_change=1e-14)
        cur_val = [-1e9]

        def closure():
            opt.zero_grad()
            As = []
            for X in Xs:
                Q, _ = torch.linalg.qr(X)
                As.append(Q @ Q.transpose(-1, -2).conj())
            Bs = []
            for Y in Ys:
                Q, _ = torch.linalg.qr(Y)
                Bs.append(Q @ Q.transpose(-1, -2).conj())
            Bell = build_bell_torch(torch.stack(As).unsqueeze(0), torch.stack(Bs).unsqueeze(0), d)
            ev = torch.linalg.eigvalsh(Bell)[0, -1]
            cur_val[0] = max(cur_val[0], float(ev.item()))
            loss = -ev
            loss.backward()
            return loss

        opt.step(closure)
        if cur_val[0] > best_val:
            best_val = cur_val[0]
    return best_val


def snap_chain_to_rational(d: int, alphas: np.ndarray, betas: np.ndarray, bl, br, s_vec: np.ndarray,
                           max_den_slope: int = 30, max_den_psi: int = 200):
    """
    Snap a brickwork chain strategy to EXACT rational projectors using rational tangents t = q/p:
      P(p, q) = 1/(p^2+q^2) * [[p^2, p*q], [p*q, q^2]]
    which is EXACTLY symmetric and idempotent over Q!
    """
    n_even = d // 2
    n_odd = (d - 1) // 2

    def angle_to_pq(theta, max_den):
        t = math.tan(theta)
        fr = Fraction(t).limit_denominator(max_den)
        return fr.denominator, fr.numerator  # (p, q) so cos ~ p/r, sin ~ q/r

    even_pq = [angle_to_pq(a, max_den_slope) for a in alphas]
    odd_pq = [angle_to_pq(b, max_den_slope) for b in betas]

    # Exact rational matrix construction
    def make_P2(p, q, sign=1):
        den = p * p + q * q
        return [
            [Fraction(p * p, den), Fraction(sign * p * q, den)],
            [Fraction(sign * p * q, den), Fraction(q * q, den)],
        ]

    def zero_mat():
        return [[Fraction(0) for _ in range(d)] for _ in range(d)]

    A1, A2, A3 = zero_mat(), zero_mat(), zero_mat()
    B1, B2, B3 = zero_mat(), zero_mat(), zero_mat()

    for k, (p, q) in enumerate(even_pq):
        i, j = 2 * k, 2 * k + 1
        P1 = make_P2(p, q, +1)
        P2 = make_P2(p, q, -1)
        for r in range(2):
            for c in range(2):
                A1[i + r][i + c] = P1[r][c]
                A2[i + r][i + c] = P2[r][c]
                B3[i + r][i + c] = Fraction(1, 2)
    if d % 2 == 1:
        A1[d - 1][d - 1] = Fraction(int(br[0]))
        A2[d - 1][d - 1] = Fraction(int(br[1]))
        B3[d - 1][d - 1] = Fraction(int(br[2]))

    B1[0][0] = Fraction(int(bl[0]))
    B2[0][0] = Fraction(int(bl[1]))
    A3[0][0] = Fraction(int(bl[2]))
    for k, (p, q) in enumerate(odd_pq):
        i, j = 2 * k + 1, 2 * k + 2
        P1 = make_P2(p, q, +1)
        P2 = make_P2(p, q, -1)
        for r in range(2):
            for c in range(2):
                B1[i + r][i + c] = P1[r][c]
                B2[i + r][i + c] = P2[r][c]
                A3[i + r][i + c] = Fraction(1, 2)
    if d % 2 == 0:
        B1[d - 1][d - 1] = Fraction(int(br[0]))
        B2[d - 1][d - 1] = Fraction(int(br[1]))
        A3[d - 1][d - 1] = Fraction(int(br[2]))

    # Recompute exact eigenvector of snapped rational H_eff in float, then snap to integers!
    A_fl = [np.array([[float(x) for x in row] for row in M_]) for M_ in (A1, A2, A3)]
    B_fl = [np.array([[float(x) for x in row] for row in M_]) for M_ in (B1, B2, B3)]
    H_fl = (
        np.diag(-np.diag(A_fl[0]) - 2.0 * np.diag(B_fl[0]) - np.diag(B_fl[1]))
        + A_fl[0] * (B_fl[0] + B_fl[1] + B_fl[2])
        + A_fl[1] * (B_fl[0] + B_fl[1] - B_fl[2])
        + A_fl[2] * (B_fl[0] - B_fl[1])
    )
    ev, ec = np.linalg.eigh(H_fl)
    s_opt = ec[:, -1]
    if s_opt[0] < 0:
        s_opt = -s_opt
    s_int = [int(round(x * max_den_psi)) for x in s_opt / np.max(np.abs(s_opt))]

    # Exact rational verification of projector equations and Rayleigh quotient!
    def check_proj(P):
        for i in range(d):
            for j in range(d):
                assert P[i][j] == P[j][i], "Not symmetric!"
                s = sum(P[i][k] * P[k][j] for k in range(d))
                assert s == P[i][j], f"Not idempotent at ({i},{j})!"

    for P in (A1, A2, A3, B1, B2, B3):
        check_proj(P)

    # Exact Rayleigh quotient <psi | I_3322 | psi> / <psi | psi> for |psi> = sum_k s_int[k] |k,k>
    # Using exact full tensor contraction:
    # <psi | A otimes B | psi> = sum_{k, l} s_k s_l A[k][l] B[k][l]
    def exp_AB(A_m, B_m):
        tot = Fraction(0)
        for k in range(d):
            for l in range(d):
                if A_m[k][l] != 0 and B_m[k][l] != 0:
                    tot += Fraction(s_int[k] * s_int[l]) * A_m[k][l] * B_m[k][l]
        return tot

    I_q = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    num = (
        -exp_AB(A1, I_q) - 2 * exp_AB(I_q, B1) - exp_AB(I_q, B2)
        + exp_AB(A1, B1) + exp_AB(A1, B2) + exp_AB(A1, B3)
        + exp_AB(A2, B1) + exp_AB(A2, B2) - exp_AB(A2, B3)
        + exp_AB(A3, B1) - exp_AB(A3, B2)
    )
    den = Fraction(sum(x * x for x in s_int))
    ratio = num / den
    return {
        "d": d,
        "even_pq": even_pq,
        "odd_pq": odd_pq,
        "bl": [int(x) for x in bl],
        "br": [int(x) for x in br],
        "s_int": s_int,
        "ratio_num": ratio.numerator,
        "ratio_den": ratio.denominator,
        "ratio_float": float(ratio),
        "margin": float(ratio - Fraction(1, 4)),
    }


def main():
    t0 = time.time()
    print(f"Device: {DEVICE} ({torch.cuda.get_device_name(0) if torch.cuda.is_available() else 'CPU'})")
    print("=" * 95)
    print(f"{'d':>2} | {'Real Seesaw':>14} | {'Cplx Seesaw':>14} | {'Chain Opt':>14} | {'LBFGS Escape':>14} | {'Time':>6}")
    print("-" * 95)

    results = {}
    best_chain_by_d = {}

    for d in range(2, 13):
        td = time.time()
        # Keep VRAM strictly < 1 GB
        if d <= 6:
            r_restarts, c_restarts, chunk_r, chunk_c = 1024, 512, 256, 128
        elif d <= 8:
            r_restarts, c_restarts, chunk_r, chunk_c = 1024, 512, 128, 64
        elif d <= 10:
            r_restarts, c_restarts, chunk_r, chunk_c = 512, 256, 64, 32
        else:
            r_restarts, c_restarts, chunk_r, chunk_c = 256, 128, 64, 32

        r_val, r_hits, r_A, r_B, r_Psi = batched_seesaw_gpu(
            d, n_restarts=r_restarts, chunk=chunk_r, n_iters=250, complex_mode=False, seed=42 + d
        )
        c_val, c_hits, _, _, _ = batched_seesaw_gpu(
            d, n_restarts=c_restarts, chunk=chunk_c, n_iters=250, complex_mode=True, seed=1042 + d
        )
        ch = optimize_brickwork_chain(d)
        ch_val, alphas, betas, bl, br, ch_A, ch_B, ch_s = ch
        best_chain_by_d[d] = ch

        # Try unconstrained Grassmannian L-BFGS escape from the brickwork chain (both R and C)!
        if d >= 5:
            esc_r = riemannian_lbfgs_escape(d, ch_A, ch_B, complex_mode=False, noise=0.08, n_starts=6, max_iter=100, seed=200 + d)
            esc_c = riemannian_lbfgs_escape(d, ch_A, ch_B, complex_mode=True, noise=0.08, n_starts=4, max_iter=100, seed=300 + d)
            esc_val = max(esc_r, esc_c)
        else:
            esc_val = max(r_val, c_val)

        vram_mb = torch.cuda.max_memory_allocated() / 1e6 if torch.cuda.is_available() else 0.0
        print(
            f"{d:2d} | {r_val:14.12f} | {c_val:14.12f} | {ch_val:14.12f} | {esc_val:14.12f} | {time.time()-td:5.1f}s  "
            f"(R>{0.25}:{r_hits}/{r_restarts}, C>{0.25}:{c_hits}/{c_restarts}, peakVRAM={vram_mb:.0f}MB)",
            flush=True,
        )
        results[d] = {
            "real_seesaw": r_val,
            "real_hits": r_hits,
            "real_restarts": r_restarts,
            "complex_seesaw": c_val,
            "complex_hits": c_hits,
            "complex_restarts": c_restarts,
            "chain_opt": ch_val,
            "lbfgs_escape": esc_val,
            "overall_max": max(r_val, c_val, ch_val, esc_val),
        }

    print("=" * 95)
    # Find smallest d beating 1/4 + 1e-9
    beating = [d for d in range(2, 13) if results[d]["overall_max"] > 0.25 + 1e-9]
    print(f"Dimensions strictly beating 1/4: {beating}")

    # Snap d=12 chain strategy to super-clean small exact rationals!
    d_cert = min(beating) if beating else 12
    ch_val, alphas, betas, bl, br, _, _, ch_s = best_chain_by_d[d_cert]
    # Find smallest denominators giving > 1/4 + 6.4e-5!
    best_snap = None
    for md_slope, md_psi in [(8, 30), (12, 40), (15, 60), (20, 80), (30, 120)]:
        snap = snap_chain_to_rational(d_cert, alphas, betas, bl, br, ch_s,
                                      max_den_slope=md_slope, max_den_psi=md_psi)
        print(f"Rational snap (d={d_cert}, slope_den<={md_slope}, psi_den<={md_psi}): "
              f"{snap['ratio_float']:.12f} (margin = {snap['margin']:+.3e}), "
              f"even_pq={snap['even_pq']}, odd_pq={snap['odd_pq']}")
        if snap["margin"] > 0 and (best_snap is None or snap["margin"] > best_snap["margin"]):
            best_snap = snap

    out_path = Path(__file__).resolve().parent / "i3322_sweep_results.json"
    out_path.write_text(json.dumps({
        "sweep": results,
        "smallest_beating_dim": d_cert,
        "rational_cert": best_snap,
        "elapsed_s": time.time() - t0,
    }, indent=2))
    print(f"Saved results to {out_path} in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
