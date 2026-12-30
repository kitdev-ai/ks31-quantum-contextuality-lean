"""Validation Gate 0: Recover CK31, Peres 33, Penrose 33 (C^3), and Schuette 33 from raw adjacency ONLY."""
from __future__ import annotations

import json
import os
import time
from pathlib import Path

import numpy as np
import torch

from .algebraic_snapper import snap_to_algebraic_ring
from .dag_compiler import compile_propagation_dag
from .gpu_embedder import embed_graph_gpu, ensure_vram_cap
from .ks_utils import dpll_refutation_nodes, get_benchmark, graph_stats, is_010_colorable


def run_gate0() -> dict:
    ensure_vram_cap()
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Warm up CUDA context once (so per-benchmark timings are accurate)
    if torch.cuda.is_available():
        _ = torch.randn(16, 3, device="cuda")
        torch.cuda.synchronize()

    tests = [
        ("CK31", "ck31", "real"),
        ("Peres33", "peres33", "real"),
        ("Penrose33_C3", "penrose33", "complex"),
        ("Schuette33", "schuette33", "real"),
    ]

    results = {}
    all_passed = True

    for label, bench_name, mode in tests:
        n, edges, _ = get_benchmark(bench_name)
        # Deliberately pass ONLY (n, edges) — zero coordinate hints!
        stats = graph_stats(n, edges)
        sat, _ = is_010_colorable(n, edges)
        dpll_nodes = dpll_refutation_nodes(n, edges)

        t_start = time.perf_counter()
        dag = compile_propagation_dag(n, edges, mode=mode)
        t_compile = time.perf_counter() - t_start

        t_emb0 = time.perf_counter()
        emb = embed_graph_gpu(
            dag,
            batch_size=8192,
            adam_steps=250,
            lr=0.06,
            top_k_polish=128,
            lm_iters=35,
            seed=42,
        )
        t_emb = time.perf_counter() - t_emb0

        t_snap0 = time.perf_counter()
        if emb.success and emb.best_theta is not None:
            snap = snap_to_algebraic_ring(dag, emb.best_theta, dps=120)
        else:
            snap = None
        t_snap = time.perf_counter() - t_snap0
        total_t = time.perf_counter() - t_start

        peak_vram_mb = (
            torch.cuda.max_memory_allocated() / (1024 * 1024)
            if torch.cuda.is_available()
            else 0.0
        )

        passed = (
            (not sat)
            and emb.success
            and snap is not None
            and snap.polished_ok
            and snap.snapped_ok
            and snap.all_edges_exact_zero
            and snap.all_pairs_distinct
            and snap.is_010_uncolorable
            and total_t < 30.0
        )
        if mode == "complex" and snap is not None and snap.bargmann_nonreal_witness is None:
            passed = False

        if label in ("CK31", "Peres33", "Penrose33_C3") and not passed:
            all_passed = False

        rec = {
            "label": label,
            "mode": mode,
            "n": n,
            "m": len(edges),
            "num_triangles": stats["num_triangles"],
            "dpll_refutation_nodes": dpll_nodes,
            "d_eff": dag.d_eff,
            "num_seeds": len(dag.seed_vertices),
            "num_residual_edges": len(dag.residual_edges),
            "dag_summary": dag.summary(),
            "compile_time_s": round(t_compile, 4),
            "stage1_time_s": round(emb.stage1_time_s, 4),
            "stage2_time_s": round(emb.stage2_time_s, 4),
            "snap_time_s": round(t_snap, 4),
            "total_time_s": round(total_t, 4),
            "gpu_max_orth_err": emb.best_max_orth_err,
            "gpu_max_pair_overlap": emb.best_max_pair_overlap,
            "gpu_num_converged": emb.num_converged,
            "polish_max_err": snap.polish_max_err if snap else None,
            "snapped_ring": snap.ring_name if snap else None,
            "all_edges_exact_zero": snap.all_edges_exact_zero if snap else False,
            "all_pairs_distinct": snap.all_pairs_distinct if snap else False,
            "is_010_uncolorable": snap.is_010_uncolorable if snap else False,
            "bargmann_nonreal_witness": snap.bargmann_nonreal_witness if snap else None,
            "notes": snap.notes if snap else "Embedding failed",
            "peak_vram_mb": round(peak_vram_mb, 2),
            "passed": passed,
            "exact_rays_sample": snap.exact_rays_str[:6] if (snap and snap.exact_rays_str) else None,
        }
        results[label] = rec

        print(f"\n=== GATE 0: {label} ({mode}) ===")
        print(f"  Graph: n={n}, |E|={len(edges)}, |T|={stats['num_triangles']}, 010-uncolorable={not sat}, DPLL={dpll_nodes}")
        print(f"  DAG:   {dag.summary()}")
        print(f"  GPU:   max_orth={emb.best_max_orth_err:.3e}, max_ov={emb.best_max_pair_overlap:.5f}, converged={emb.num_converged}/{emb.num_survivors}")
        print(f"  Time:  compile={t_compile:.3f}s, stage1={emb.stage1_time_s:.3f}s, stage2={emb.stage2_time_s:.3f}s, snap={t_snap:.3f}s, TOTAL={total_t:.3f}s")
        if snap:
            print(f"  Snap:  polished_ok={snap.polished_ok} (err={snap.polish_max_err:.2e}), ring={snap.ring_name}, exact_zero={snap.all_edges_exact_zero}, distinct={snap.all_pairs_distinct}")
            if snap.bargmann_nonreal_witness:
                print(f"  Bargmann witness (proves C^3 != R^3): {snap.bargmann_nonreal_witness}")
            print(f"  Notes: {snap.notes}")
        print(f"  Peak VRAM: {peak_vram_mb:.1f} MB | PASSED: {passed}")

    summary = {"all_mandatory_passed": all_passed, "benchmarks": results}
    with open(out_dir / "gate0_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\n>>> GATE 0 OVERALL MANDATORY PASSED: {all_passed} <<<")
    return summary


if __name__ == "__main__":
    run_gate0()
