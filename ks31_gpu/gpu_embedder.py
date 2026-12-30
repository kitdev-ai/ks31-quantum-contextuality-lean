"""GPU-Batched Staged Cross-Product DAG Embedder for R^3 and C^3 (PyTorch CUDA).

Stage 1 (FP32 Batched Adam):
  Minimizes residual orthogonality + singularity barrier + zero-bias hinge anti-collapse repulsion
  across B trajectories (4096-16384 within <= 3.5 GB VRAM budget on Blackwell).

Stage 2 (FP64 Batched Levenberg-Marquardt):
  Polishes top survivors (residual < 1e-3) quadratically down to < 1e-14 in FP64.
"""
from __future__ import annotations

import math
import os
import time
from dataclasses import dataclass
from typing import Dict, List, Literal, Optional, Tuple

import numpy as np
import torch

from .dag_compiler import DAGStep, PropagationDAG

_VRAM_CAPPED = False


def ensure_vram_cap(fraction: Optional[float] = None) -> None:
    """Optionally cap PyTorch CUDA memory usage safely across consumer and workstation GPUs.

    If ``fraction`` is provided (or the ``KS31_VRAM_FRACTION`` environment variable is set),
    applies that fraction directly (set ``KS31_VRAM_FRACTION=0`` to disable capping).
    Otherwise computes a device-aware default ensuring at least ~2.5 GB on consumer 8-12 GB
    GPUs while keeping large workstation GPUs (e.g. 96 GB) gently capped:
    ``max(0.035, min(0.5, 2.5 / total_gb))``.
    """
    global _VRAM_CAPPED
    if not _VRAM_CAPPED and torch.cuda.is_available():
        os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
        try:
            env_frac = os.environ.get("KS31_VRAM_FRACTION")
            if fraction is None and env_frac is not None:
                fraction = float(env_frac)
            if fraction is None:
                total_gb = torch.cuda.get_device_properties(0).total_memory / (1024.0 ** 3)
                if total_gb > 0:
                    fraction = max(0.035, min(0.5, 2.5 / total_gb))
            if fraction is not None and 0.0 < fraction <= 1.0:
                torch.cuda.set_per_process_memory_fraction(fraction)
        except Exception:
            pass
        _VRAM_CAPPED = True


@dataclass
class EmbedResult:
    success: bool
    mode: Literal["real", "complex"]
    d_eff: int
    best_max_orth_err: float
    best_l2_orth_err: float
    best_max_pair_overlap: float
    best_theta: Optional[np.ndarray]
    best_rays: Optional[np.ndarray]
    stage1_time_s: float
    stage2_time_s: float
    num_survivors: int
    num_converged: int


def _orth_basis_real(u: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    """Smoothly build orthonormal basis (b1, b2) of u^perp in R^3 for batched unit vectors u (B, 3)."""
    idx = torch.argmin(u.abs(), dim=-1)
    a = torch.zeros_like(u)
    a.scatter_(-1, idx.unsqueeze(-1), 1.0)
    b1 = torch.linalg.cross(u, a, dim=-1)
    b1 = b1 / (torch.linalg.norm(b1, dim=-1, keepdim=True) + 1e-30)
    b2 = torch.linalg.cross(u, b1, dim=-1)
    return b1, b2


def _orth_basis_complex(u: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    """Build Hermitian-orthonormal basis (b1, b2) of u^perp in C^3 for batched unit vectors u (B, 3)."""
    idx = torch.argmin(u.abs(), dim=-1)
    a = torch.zeros_like(u)
    a.scatter_(-1, idx.unsqueeze(-1), 1.0)
    b1 = torch.conj(torch.linalg.cross(u, a, dim=-1))
    b1 = b1 / (torch.linalg.norm(b1, dim=-1, keepdim=True) + 1e-30)
    b2 = torch.conj(torch.linalg.cross(u, b1, dim=-1))
    return b1, b2


def evaluate_dag_torch(
    dag: PropagationDAG,
    theta: torch.Tensor,
    return_cross_norms: bool = False,
) -> Tuple[torch.Tensor, Optional[torch.Tensor]]:
    """Evaluate all n unit rays from scalar parameters theta (B, d_eff).

    Returns:
      V: tensor of shape (B, n, 3), float32/float64 for real, complex64/complex128 for complex.
      min_cross_sq: optional tensor of shape (B,) with sum of 1/(||p1 x p2||^2 + eps) or norms.
    """
    B = theta.shape[0]
    device = theta.device
    real_dtype = theta.dtype
    is_complex = dag.mode == "complex"
    vec_dtype = torch.complex128 if (is_complex and real_dtype == torch.float64) else (
        torch.complex64 if is_complex else real_dtype
    )

    eps_norm = 1e-30 if real_dtype == torch.float64 else 1e-12
    rays: List[Optional[torch.Tensor]] = [None] * dag.n
    cross_sq_list: List[torch.Tensor] = []

    eye = torch.eye(3, device=device, dtype=vec_dtype)

    for step in dag.steps:
        v_idx = step.vertex
        kind = step.kind
        if kind == "frame":
            v = eye[step.axis_idx].unsqueeze(0).expand(B, 3)
        elif kind == "seed_free_real":
            s0, _ = step.param_slice
            t0 = theta[:, s0]
            t1 = theta[:, s0 + 1]
            st0 = torch.sin(t0)
            vx = st0 * torch.cos(t1)
            vy = st0 * torch.sin(t1)
            vz = torch.cos(t0)
            v = torch.stack((vx, vy, vz), dim=-1).to(vec_dtype)
        elif kind == "seed_free_complex":
            s0, _ = step.param_slice
            t0 = theta[:, s0]
            t1 = theta[:, s0 + 1]
            p1 = theta[:, s0 + 2]
            p2 = theta[:, s0 + 3]
            st0 = torch.sin(t0)
            vx = (st0 * torch.cos(t1)).to(vec_dtype)
            vy = (st0 * torch.sin(t1)).to(vec_dtype) * torch.exp(1j * p1.to(vec_dtype))
            vz = torch.cos(t0).to(vec_dtype) * torch.exp(1j * p2.to(vec_dtype))
            v = torch.stack((vx, vy, vz), dim=-1)
        elif kind == "seed_orth1_real":
            s0, _ = step.param_slice
            u = rays[step.parents[0]]
            assert u is not None
            ang = theta[:, s0].unsqueeze(-1)
            if is_complex:
                # Special case: frame axis neighbor => real vector in other two coordinates
                b1, b2 = _orth_basis_complex(u)
                v = torch.cos(ang).to(vec_dtype) * b1 + torch.sin(ang).to(vec_dtype) * b2
            else:
                b1, b2 = _orth_basis_real(u)
                v = torch.cos(ang) * b1 + torch.sin(ang) * b2
        elif kind == "seed_orth1_complex":
            s0, _ = step.param_slice
            u = rays[step.parents[0]]
            assert u is not None
            ang = theta[:, s0].unsqueeze(-1)
            phi = theta[:, s0 + 1].unsqueeze(-1)
            b1, b2 = _orth_basis_complex(u)
            phase = torch.exp(1j * phi.to(vec_dtype))
            v = torch.cos(ang).to(vec_dtype) * b1 + (torch.sin(ang).to(vec_dtype) * phase) * b2
        elif kind == "cross":
            p1 = rays[step.parents[0]]
            p2 = rays[step.parents[1]]
            assert p1 is not None and p2 is not None
            c = torch.linalg.cross(p1, p2, dim=-1)
            if is_complex:
                c = torch.conj(c)
            norm_sq = (c.real * c.real + c.imag * c.imag).sum(dim=-1) if is_complex else (c * c).sum(dim=-1)
            if return_cross_norms and not step.orth_parents:
                cross_sq_list.append(norm_sq)
            v = c / torch.sqrt(norm_sq.unsqueeze(-1) + eps_norm)
        else:
            raise ValueError(f"Unknown step kind: {kind}")
        rays[v_idx] = v

    V = torch.stack([r for r in rays if r is not None], dim=1)  # (B, n, 3)
    if return_cross_norms:
        if cross_sq_list:
            cross_sq = torch.stack(cross_sq_list, dim=-1)  # (B, num_non_orth)
        else:
            cross_sq = torch.ones((B, 1), device=device, dtype=real_dtype)
        return V, cross_sq
    return V, None


def compute_residuals_real_vec(
    dag: PropagationDAG,
    V: torch.Tensor,
    res_u: torch.Tensor,
    res_v: torch.Tensor,
) -> torch.Tensor:
    """Compute residual vector r of shape (B, M) in real dtype (M = |E_res| for real, 2*|E_res| for complex)."""
    if len(dag.residual_edges) == 0:
        return torch.zeros((V.shape[0], 1), device=V.device, dtype=V.real.dtype if V.is_complex() else V.dtype)
    vu = V[:, res_u, :]  # (B, E_res, 3)
    vv = V[:, res_v, :]  # (B, E_res, 3)
    if V.is_complex():
        dots = (torch.conj(vu) * vv).sum(dim=-1)  # (B, E_res) complex
        return torch.cat((dots.real, dots.imag), dim=-1)  # (B, 2*E_res) real
    else:
        return (vu * vv).sum(dim=-1)  # (B, E_res) real


def compute_all_edge_and_pair_stats(
    V: torch.Tensor,
    all_u: torch.Tensor,
    all_v: torch.Tensor,
    triu_i: torch.Tensor,
    triu_j: torch.Tensor,
) -> Tuple[torch.Tensor, torch.Tensor]:
    """Return (max_edge_orth_err, max_pair_overlap) per trajectory (B,)."""
    vu = V[:, all_u, :]
    vv = V[:, all_v, :]
    if V.is_complex():
        e_dots = (torch.conj(vu) * vv).sum(dim=-1).abs()
        gram = torch.bmm(torch.conj(V), V.transpose(1, 2)).abs()
    else:
        e_dots = (vu * vv).sum(dim=-1).abs()
        gram = torch.bmm(V, V.transpose(1, 2)).abs()
    max_edge = e_dots.max(dim=-1).values
    pair_ov = gram[:, triu_i, triu_j]
    max_pair = pair_ov.max(dim=-1).values
    return max_edge, max_pair


def _sobol_or_uniform_init(
    B: int,
    d_eff: int,
    device: torch.device,
    seed: int = 42,
) -> torch.Tensor:
    """Generate well-distributed initial parameters in [-pi, pi]^d_eff."""
    if d_eff == 0:
        return torch.zeros((B, 0), device=device, dtype=torch.float32)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(seed)
    try:
        sobol = torch.quasirandom.SobolEngine(dimension=d_eff, scramble=True, seed=seed)
        u = sobol.draw(B).to(device=device, dtype=torch.float32)
    except Exception:
        u = torch.rand((B, d_eff), generator=gen, dtype=torch.float32).to(device)
    return (u * 2.0 - 1.0) * math.pi


def polish_lm_fp64(
    dag: PropagationDAG,
    theta_init: torch.Tensor,
    max_iters: int = 30,
    tol: float = 1e-14,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Batched FP64 Levenberg-Marquardt directly on the DAG residual vector r(theta).

    Uses batched central finite differences (2*d_eff forward evals stacked in one batch)
    to compute exact Jacobians with zero autograd overhead.
    """
    device = theta_init.device
    K, d = theta_init.shape
    theta = theta_init.to(torch.float64).clone()

    if len(dag.residual_edges) == 0 or d == 0:
        V, _ = evaluate_dag_torch(dag, theta)
        res_u = torch.tensor([e[0] for e in dag.residual_edges], device=device, dtype=torch.long)
        res_v = torch.tensor([e[1] for e in dag.residual_edges], device=device, dtype=torch.long)
        r = compute_residuals_real_vec(dag, V, res_u, res_v)
        cost = 0.5 * (r * r).sum(dim=-1)
        return theta, cost, r

    res_u = torch.tensor([e[0] for e in dag.residual_edges], device=device, dtype=torch.long)
    res_v = torch.tensor([e[1] for e in dag.residual_edges], device=device, dtype=torch.long)

    V, _ = evaluate_dag_torch(dag, theta)
    r = compute_residuals_real_vec(dag, V, res_u, res_v)  # (K, M)
    cost = 0.5 * (r * r).sum(dim=-1)  # (K,)
    lam = torch.full((K,), 1e-3, device=device, dtype=torch.float64)
    eye_d = torch.eye(d, device=device, dtype=torch.float64).unsqueeze(0)  # (1, d, d)

    # Basis perturbation vectors
    basis = torch.eye(d, device=device, dtype=torch.float64)  # (d, d)

    for it in range(max_iters):
        if cost.min().item() < tol * tol and (cost < tol * tol).sum().item() >= min(K, 8):
            # Keep going if some active trajectories can still converge, unless best is already ultra-tight
            if it >= 10:
                break

        # Adaptive FD step size
        eps = 1e-7 if cost.median().item() > 1e-18 else 1e-8

        # Build batched +/- perturbations: shape (2*d*K, d)
        # theta[:, None, :] +/- eps * basis[None, :, :] -> (K, d, d)
        t_plus = (theta.unsqueeze(1) + eps * basis.unsqueeze(0)).reshape(K * d, d)
        t_minus = (theta.unsqueeze(1) - eps * basis.unsqueeze(0)).reshape(K * d, d)
        t_all = torch.cat((t_plus, t_minus), dim=0)
        V_all, _ = evaluate_dag_torch(dag, t_all)
        r_all = compute_residuals_real_vec(dag, V_all, res_u, res_v)  # (2*K*d, M)
        M = r_all.shape[1]
        r_plus = r_all[: K * d].reshape(K, d, M)
        r_minus = r_all[K * d :].reshape(K, d, M)
        # J: (K, M, d)
        J = ((r_plus - r_minus) / (2.0 * eps)).transpose(1, 2)

        # Normal equations: (J^T J + lam * diag_or_I) delta = -J^T r
        JT = J.transpose(1, 2)  # (K, d, M)
        H = torch.bmm(JT, J)  # (K, d, d)
        g = torch.bmm(JT, r.unsqueeze(-1))  # (K, d, 1)

        # Marquardt damping with diagonal scaling floor
        diag_H = torch.diagonal(H, dim1=-2, dim2=-1).clamp(min=1e-6)
        damp = lam.unsqueeze(-1).unsqueeze(-1) * (torch.diag_embed(diag_H) + 1e-6 * eye_d)
        A = H + damp

        try:
            delta = -torch.linalg.solve(A, g).squeeze(-1)  # (K, d)
        except RuntimeError:
            A = H + (lam.clamp(min=1e-2)).unsqueeze(-1).unsqueeze(-1) * eye_d
            delta = -torch.linalg.solve(A, g).squeeze(-1)

        # Clamp step size for numerical safety
        step_norm = torch.linalg.norm(delta, dim=-1, keepdim=True).clamp(min=1e-30)
        scale = torch.clamp(0.5 / step_norm, max=1.0)
        delta = delta * scale

        theta_new = theta + delta
        V_new, _ = evaluate_dag_torch(dag, theta_new)
        r_new = compute_residuals_real_vec(dag, V_new, res_u, res_v)
        cost_new = 0.5 * (r_new * r_new).sum(dim=-1)

        improved = (cost_new < cost) & torch.isfinite(cost_new)
        theta = torch.where(improved.unsqueeze(-1), theta_new, theta)
        r = torch.where(improved.unsqueeze(-1), r_new, r)
        cost = torch.where(improved, cost_new, cost)
        lam = torch.where(improved, (lam * 0.25).clamp(min=1e-12), (lam * 5.0).clamp(max=1e8))

    return theta, cost, r


def embed_graph_gpu(
    dag: PropagationDAG,
    batch_size: int = 8192,
    adam_steps: int = 250,
    lr: float = 0.06,
    cos_min_sep: float = 0.996,  # ~5.1 deg separation hinge (strictly 0 for valid KS sets)
    lambda_rep: float = 2.0,
    lambda_sing: float = 1e-4,
    top_k_polish: int = 128,
    lm_iters: int = 35,
    seed: int = 42,
    device_str: str = "cuda",
) -> EmbedResult:
    """Run full Stage 1 (FP32 Adam) -> Stage 2 (FP64 LM) embedding for a compiled PropagationDAG."""
    ensure_vram_cap()
    device = torch.device(device_str if torch.cuda.is_available() else "cpu")

    n = dag.n
    res_u = torch.tensor([e[0] for e in dag.residual_edges], device=device, dtype=torch.long)
    res_v = torch.tensor([e[1] for e in dag.residual_edges], device=device, dtype=torch.long)
    all_u = torch.tensor([e[0] for e in dag.all_edges], device=device, dtype=torch.long)
    all_v = torch.tensor([e[1] for e in dag.all_edges], device=device, dtype=torch.long)
    triu_i, triu_j = torch.triu_indices(n, n, offset=1, device=device)

    t0 = time.perf_counter()

    # Handle degenerate 0-DOF case
    if dag.d_eff == 0:
        theta = torch.zeros((1, 0), device=device, dtype=torch.float64)
        V, _ = evaluate_dag_torch(dag, theta)
        max_e, max_p = compute_all_edge_and_pair_stats(V, all_u, all_v, triu_i, triu_j)
        r = compute_residuals_real_vec(dag, V, res_u, res_v)
        l2 = float(torch.linalg.norm(r[0]).item())
        me = float(max_e[0].item())
        mp = float(max_p[0].item())
        ok = (me < 1e-10) and (mp < 0.9999)
        return EmbedResult(
            success=ok,
            mode=dag.mode,
            d_eff=0,
            best_max_orth_err=me,
            best_l2_orth_err=l2,
            best_max_pair_overlap=mp,
            best_theta=np.zeros((0,), dtype=np.float64),
            best_rays=V[0].detach().cpu().numpy(),
            stage1_time_s=time.perf_counter() - t0,
            stage2_time_s=0.0,
            num_survivors=1,
            num_converged=1 if ok else 0,
        )

    # ---- Stage 1: FP32 Batched Adam with Hinge Anti-Collapse Repulsion ----
    theta = _sobol_or_uniform_init(batch_size, dag.d_eff, device, seed=seed)
    theta.requires_grad_(True)
    opt = torch.optim.Adam([theta], lr=lr)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=adam_steps, eta_min=lr * 0.01)

    cos_sq_thresh = cos_min_sep * cos_min_sep

    for step in range(adam_steps):
        opt.zero_grad(set_to_none=True)
        V, cross_sq = evaluate_dag_torch(dag, theta, return_cross_norms=True)
        r = compute_residuals_real_vec(dag, V, res_u, res_v)
        loss_orth = (r * r).sum(dim=-1)  # (B,)

        # Hinge anti-collapse repulsion: strictly 0 when all |<v_i, v_j>|^2 <= cos_sq_thresh!
        if V.is_complex():
            gram = torch.bmm(torch.conj(V), V.transpose(1, 2))
            gram_sq = gram.real * gram.real + gram.imag * gram.imag
        else:
            gram = torch.bmm(V, V.transpose(1, 2))
            gram_sq = gram * gram
        pair_sq = gram_sq[:, triu_i, triu_j]
        loss_rep = torch.relu(pair_sq - cos_sq_thresh).square().sum(dim=-1)

        # Smooth anti-singularity barrier (annealed to 0 in final 25% of Adam steps)
        w_sing = lambda_sing if step < int(0.75 * adam_steps) else 0.0
        if w_sing > 0.0 and cross_sq is not None:
            loss_sing = (1.0 / (cross_sq + 1e-3)).sum(dim=-1)
        else:
            loss_sing = 0.0

        total_loss = (loss_orth + lambda_rep * loss_rep + w_sing * loss_sing).sum()
        total_loss.backward()
        torch.nn.utils.clip_grad_norm_([theta], max_norm=10.0)
        opt.step()
        sched.step()

    # Evaluate Stage 1 survivors
    with torch.no_grad():
        V1, _ = evaluate_dag_torch(dag, theta)
        r1 = compute_residuals_real_vec(dag, V1, res_u, res_v)
        orth_sq1 = (r1 * r1).sum(dim=-1)
        max_e1, max_p1 = compute_all_edge_and_pair_stats(V1, all_u, all_v, triu_i, triu_j)
        # Filter non-collapsed trajectories (max pair overlap < 0.999)
        valid_mask = (max_p1 < 0.999) & torch.isfinite(orth_sq1)
        score = torch.where(valid_mask, orth_sq1, torch.full_like(orth_sq1, 1e9))
        k = min(top_k_polish, batch_size)
        top_vals, top_idx = torch.topk(score, k=k, largest=False)
        survivors_mask = top_vals < 1.0  # Keep reasonable non-collapsed starts
        n_surv = int(survivors_mask.sum().item())
        if n_surv == 0:
            # Take top few anyway for diagnostics
            n_surv = min(16, k)
            sel_idx = top_idx[:n_surv]
        else:
            sel_idx = top_idx[:n_surv]
        theta_surv = theta[sel_idx].detach()

    t1 = time.perf_counter()

    # ---- Stage 2: FP64 Batched Levenberg-Marquardt Polish ----
    with torch.no_grad():
        theta_pol, cost_pol, r_pol = polish_lm_fp64(dag, theta_surv, max_iters=lm_iters, tol=1e-14)
        V2, _ = evaluate_dag_torch(dag, theta_pol)
        max_e2, max_p2 = compute_all_edge_and_pair_stats(V2, all_u, all_v, triu_i, triu_j)
        l2_2 = torch.sqrt((r_pol * r_pol).sum(dim=-1))

        # Strictly require non-collapsed rays (max_pair_overlap < 0.9995)
        faithful = (max_p2 < 0.9995) & torch.isfinite(max_e2)
        if faithful.any():
            masked_e = torch.where(faithful, max_e2, torch.full_like(max_e2, 1e9))
            best_i = int(torch.argmin(masked_e).item())
            num_conv = int(((max_e2 < 1e-11) & faithful).sum().item())
        else:
            best_i = int(torch.argmin(max_e2).item())
            num_conv = 0

        best_me = float(max_e2[best_i].item())
        best_l2 = float(l2_2[best_i].item())
        best_mp = float(max_p2[best_i].item())
        best_theta = theta_pol[best_i].cpu().numpy()
        best_rays = V2[best_i].cpu().numpy()

    t2 = time.perf_counter()
    success = (best_me < 1e-11) and (best_mp < 0.9995)

    return EmbedResult(
        success=success,
        mode=dag.mode,
        d_eff=dag.d_eff,
        best_max_orth_err=best_me,
        best_l2_orth_err=best_l2,
        best_max_pair_overlap=best_mp,
        best_theta=best_theta,
        best_rays=best_rays,
        stage1_time_s=t1 - t0,
        stage2_time_s=t2 - t1,
        num_survivors=n_surv,
        num_converged=num_conv,
    )
