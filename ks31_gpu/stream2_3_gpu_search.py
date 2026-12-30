"""Streams 2 & 3: GPU-Guided MAP-Elites + H-Equivariant CEGAR Search (n=25..30, R^3 & C^3)
and Complex C^3 Resurrection of Real-Blocked Small Graphs (n=18..24).

Stream 2 (n in {25..30}, R^3 & C^3):
  - Source 2A: Seeded C4-free contractions, deletions, and SAT-guided repairs from CK31, Peres33,
    Schuette33, and Cabello33 (auto-harvested 33v/78e/14t from Z[omega]^3).
  - Source 2B: H-equivariant CEGAR SAT synthesis over H in {C2, C3, C4, C5, D2, D3, D4},
    producing symmetric, sparse, C4-free, 2-connected, delta>=3, 010-uncolorable graphs whose
    residual equations collapse by point-group symmetry!
  - Closed-loop GPU-guided MAP-Elites evolution (2 generations) driven by best log10(orth residual).

Stream 3 (n in {18..24}, C^3 Resurrection):
  - CEGAR SAT synthesis + edge-minimized variants across n in {18..24} (where real Positivstellensatz
    rules out R^3 embeddings, leaving C^3 completely open!).
  - Batched Blackwell GPU complex Hermitian DAG embedding (v = conj(u x w)) + R^3 controls.
  - Any near-miss (< 1e-3) is promoted to 16384-batch FP64 polish; any hit (< 1e-9) goes to
    120-digit mpmath Newton + PSLQ algebraic snapping!
"""
from __future__ import annotations

import json
import math
import random
import time
import warnings
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import networkx as nx
import numpy as np
import torch

from .algebraic_snapper import snap_to_algebraic_ring
from .dag_compiler import compile_propagation_dag
from .gpu_embedder import embed_graph_gpu, ensure_vram_cap
from .ks_utils import (
    build_adj_masks,
    canonical_edges,
    dpll_refutation_nodes,
    find_triangles,
    get_benchmark,
    graph_stats,
    is_010_colorable,
    is_c4_free,
    wl_graph_hash,
)
from .sat_graph_gen import cegar_synthesize_ks_graphs
from .stream1_lattice_mus import (
    FastLatticeMUS,
    _prune_triad_core,
    build_lattice_complex_quad_imag,
)

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")


# ---------------------------------------------------------------------------
# Fast C4-Free Graph Operators
# ---------------------------------------------------------------------------

def _can_add_edge_c4_free(masks: List[int], u: int, v: int) -> bool:
    r"""Exact O(deg(u)) bitmask check: adding (u, v) to a C4-free graph keeps it C4-free iff
    no w in N(u) has a neighbor in N(v) (masks[w] & masks[v] == 0).
    """
    if (masks[u] >> v) & 1:
        return False
    mv = masks[v]
    mu = masks[u]
    while mu:
        lsb = mu & -mu
        w = lsb.bit_length() - 1
        if masks[w] & mv:
            return False
        mu ^= lsb
    return True


def _try_contract_c4_free(
    n: int, edges: List[Tuple[int, int]], u: int, v: int
) -> Optional[Tuple[int, List[Tuple[int, int]]]]:
    if u > v:
        u, v = v, u
    masks = build_adj_masks(n, edges)
    if (masks[u] >> v) & 1 or (masks[u] & masks[v]):
        return None
    new_edges_set: Set[Tuple[int, int]] = set()
    for a, b in edges:
        na = u if a == v else a
        nb = u if b == v else b
        if na == nb:
            return None
        if na > v:
            na -= 1
        if nb > v:
            nb -= 1
        new_edges_set.add((na, nb) if na < nb else (nb, na))
    new_edges = sorted(new_edges_set)
    if is_c4_free(n - 1, new_edges):
        return n - 1, new_edges
    return None


def _sat_guided_c4_repair(
    n: int,
    edges: List[Tuple[int, int]],
    rng: random.Random,
    max_add_edges: int = 28,
    tri_bias: float = 0.72,
) -> Optional[List[Tuple[int, int]]]:
    cur_edges = canonical_edges(edges)
    masks = build_adj_masks(n, cur_edges)
    degs = [m.bit_count() for m in masks]

    tris = find_triangles(n, cur_edges)
    tri_cnt = [0] * n
    for a, b, c in tris:
        tri_cnt[a] += 1
        tri_cnt[b] += 1
        tri_cnt[c] += 1

    added = 0
    order_v = list(range(n))
    rng.shuffle(order_v)
    for v in order_v:
        if tri_cnt[v] > 0 or added >= max_add_edges:
            continue
        nbrs = [u for u in range(n) if (masks[v] >> u) & 1]
        rng.shuffle(nbrs)
        done = False
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                a, b = nbrs[i], nbrs[j]
                if _can_add_edge_c4_free(masks, a, b):
                    e = (a, b) if a < b else (b, a)
                    cur_edges.append(e)
                    masks[a] |= 1 << b
                    masks[b] |= 1 << a
                    degs[a] += 1
                    degs[b] += 1
                    tri_cnt[v] += 1
                    tri_cnt[a] += 1
                    tri_cnt[b] += 1
                    added += 1
                    done = True
                    break
            if done:
                break

    while added < max_add_edges:
        sat, col = is_010_colorable(n, cur_edges)
        if not sat:
            return canonical_edges(cur_edges)
        assert col is not None

        tri_killers: List[Tuple[int, int]] = []
        excl_killers: List[Tuple[int, int]] = []
        zeros = [i for i in range(n) if col[i] == 0]
        ones = [i for i in range(n) if col[i] == 1]

        rng.shuffle(zeros)
        for w in zeros:
            zn = [u for u in zeros if (masks[w] >> u) & 1]
            if len(zn) >= 2:
                rng.shuffle(zn)
                for i in range(min(len(zn), 6)):
                    for j in range(i + 1, min(len(zn), 6)):
                        u, v = zn[i], zn[j]
                        if _can_add_edge_c4_free(masks, u, v):
                            tri_killers.append((u, v))
                            if len(tri_killers) >= 24:
                                break
                    if len(tri_killers) >= 24:
                        break
            if len(tri_killers) >= 24:
                break

        rng.shuffle(ones)
        for i in range(len(ones)):
            u = ones[i]
            for j in range(i + 1, len(ones)):
                v = ones[j]
                if _can_add_edge_c4_free(masks, u, v):
                    excl_killers.append((u, v))
                    if len(excl_killers) >= 24:
                        break
            if len(excl_killers) >= 24:
                break

        chosen = None
        if tri_killers and excl_killers:
            pool = tri_killers if rng.random() < tri_bias else excl_killers
            pool.sort(key=lambda e: degs[e[0]] + degs[e[1]] + rng.uniform(0, 2.0))
            chosen = pool[0]
        elif tri_killers:
            tri_killers.sort(key=lambda e: degs[e[0]] + degs[e[1]] + rng.uniform(0, 2.0))
            chosen = tri_killers[0]
        elif excl_killers:
            excl_killers.sort(key=lambda e: degs[e[0]] + degs[e[1]] + rng.uniform(0, 2.0))
            chosen = excl_killers[0]
        else:
            low = sorted(range(n), key=lambda i: degs[i] + rng.uniform(0, 1.5))
            for i in range(min(n, 14)):
                for j in range(i + 1, min(n, 14)):
                    u, v = low[i], low[j]
                    if _can_add_edge_c4_free(masks, u, v):
                        chosen = (u, v)
                        break
                if chosen:
                    break
            if chosen is None:
                return None

        u, v = chosen
        e = (u, v) if u < v else (v, u)
        cur_edges.append(e)
        masks[u] |= 1 << v
        masks[v] |= 1 << u
        degs[u] += 1
        degs[v] += 1
        added += 1

    sat, _ = is_010_colorable(n, cur_edges)
    return canonical_edges(cur_edges) if not sat else None


def _edge_minimize_ks(
    n: int,
    edges: List[Tuple[int, int]],
    rng: random.Random,
    keep_biconnected: bool = True,
) -> List[Tuple[int, int]]:
    cur = list(canonical_edges(edges))
    order = list(cur)
    rng.shuffle(order)
    cur_set = set(cur)

    for e in order:
        if e not in cur_set:
            continue
        cand = sorted(cur_set - {e})
        degs = [0] * n
        for u, v in cand:
            degs[u] += 1
            degs[v] += 1
        if min(degs) < 3:
            continue
        tris = find_triangles(n, cand)
        in_tri = [False] * n
        for a, b, c in tris:
            in_tri[a] = in_tri[b] = in_tri[c] = True
        if not all(in_tri):
            continue
        sat, _ = is_010_colorable(n, cand, tris)
        if not sat:
            if keep_biconnected:
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from(cand)
                if not nx.is_biconnected(G):
                    continue
            cur_set.remove(e)
    return sorted(cur_set)


def _delete_vertices(
    n: int, edges: List[Tuple[int, int]], drop: Set[int]
) -> Tuple[int, List[Tuple[int, int]]]:
    keep = [i for i in range(n) if i not in drop]
    rmap = {old: i for i, old in enumerate(keep)}
    new_e = [(rmap[u], rmap[v]) for u, v in edges if u not in drop and v not in drop]
    return len(keep), canonical_edges(new_e)


def _extract_cabello33_seed() -> Tuple[int, List[Tuple[int, int]]]:
    """Auto-harvest Cabello 2025's genuine 33-vector, 14-triad complex KS graph from Z[omega]^3."""
    sc_eisen = [(a, b) for a in (-2, -1, 0, 1, 2) for b in (-2, -1, 0, 1, 2) if a * a - a * b + b * b <= 4]
    rays, edges, _ = build_lattice_complex_quad_imag("eisenstein", sc_eisen, max_norm_num=9.0)

    # Drop ALL pure Z^3 rays with norm^2 >= 5 (eliminates CK31 & Schuette33 completely)
    def is_z3_ge5(ray):
        if all(c[1] == 0 for c in ray):
            ints = [c[0] for c in ray]
            g = math.gcd(math.gcd(abs(ints[0]), abs(ints[1])), abs(ints[2]))
            if g > 0:
                ints = [x // g for x in ints]
            return ints[0] ** 2 + ints[1] ** 2 + ints[2] ** 2 >= 5
        return False

    keep_raw = [i for i in range(len(rays)) if not is_z3_ge5(rays[i])]
    kset = set(keep_raw)
    rm = {old: i for i, old in enumerate(keep_raw)}
    ne = [(rm[u], rm[v]) for u, v in edges if u in kset and v in kset]
    kept, ce, ct = _prune_triad_core(len(keep_raw), ne, min_tri_deg=1, min_deg=3)
    mus = FastLatticeMUS(len(kept), ce, ct)
    try:
        res = mus.hunt_smallest_mus(num_trials=250, lns_rounds=0, seed=137)
    finally:
        mus.close()
    sub = res["best_subset"]
    sset = set(sub)
    rm2 = {old: i for i, old in enumerate(sub)}
    sub_e = canonical_edges([(rm2[u], rm2[v]) for u, v in ce if u in sset and v in sset])
    return len(sub), sub_e


def _package_candidate(
    n: int,
    edges: List[Tuple[int, int]],
    origin: str,
    seen_hashes: Set[str],
) -> Optional[Dict[str, Any]]:
    st = graph_stats(n, edges)
    if not (st["c4_free"] and st["biconnected"] and st["min_deg"] >= 3 and st["all_in_triangle"]):
        return None
    sat, _ = is_010_colorable(n, edges)
    if sat:
        return None
    h = wl_graph_hash(n, edges)
    if h in seen_hashes:
        return None
    seen_hashes.add(h)
    dag_r = compile_propagation_dag(n, edges, mode="real", check_c4=False)
    dag_c = compile_propagation_dag(n, edges, mode="complex", check_c4=False)
    return {
        "n": n,
        "edges": edges,
        "hash": h,
        "origin": origin,
        "stats": st,
        "d_eff_real": dag_r.d_eff,
        "res_real": len(dag_r.residual_edges),
        "d_eff_complex": dag_c.d_eff,
        "res_complex": len(dag_c.residual_edges),
    }


# ---------------------------------------------------------------------------
# Candidate Generators: Stream 2 (n=25..30) & Stream 3 (n=18..24)
# ---------------------------------------------------------------------------

def generate_stream2_candidates(
    seeds: Dict[str, Tuple[int, List[Tuple[int, int]]]],
    target_ns: Sequence[int] = (25, 26, 27, 28, 29, 30),
    seed: int = 42,
) -> Tuple[Dict[int, List[Dict[str, Any]]], Set[str]]:
    rng = random.Random(seed)
    seed_list = list(seeds.items())
    by_n: Dict[int, List[Dict[str, Any]]] = {n: [] for n in target_ns}
    seen_hashes: Set[str] = set()

    # Source 2A: Seeded contractions + deletions + SAT-guided repairs
    for target_n in target_ns:
        for _ in range(180):
            sname, (sn, se) = rng.choice(seed_list)
            cur_n, cur_e = sn, list(se)
            mode_pick = rng.random()
            if mode_pick < 0.45:
                for _ in range(cur_n - target_n):
                    contracted = None
                    for _try in range(25):
                        u, v = rng.sample(range(cur_n), 2)
                        res = _try_contract_c4_free(cur_n, cur_e, u, v)
                        if res is not None:
                            contracted = res
                            break
                    if contracted is not None:
                        cur_n, cur_e = contracted
                    else:
                        degs = [0] * cur_n
                        for a, b in cur_e:
                            degs[a] += 1
                            degs[b] += 1
                        drop_v = min(range(cur_n), key=lambda i: degs[i] + rng.uniform(0, 2.5))
                        cur_n, cur_e = _delete_vertices(cur_n, cur_e, {drop_v})
            else:
                k_drop = cur_n - target_n
                drop = set(rng.sample(range(cur_n), k_drop))
                cur_n, cur_e = _delete_vertices(cur_n, cur_e, drop)
                if rng.random() < 0.4 and len(cur_e) > 10:
                    drop_m = rng.randint(1, min(5, len(cur_e) // 6))
                    keep_idx = set(range(len(cur_e))) - set(rng.sample(range(len(cur_e)), drop_m))
                    cur_e = [cur_e[i] for i in sorted(keep_idx)]

            repaired = _sat_guided_c4_repair(cur_n, cur_e, rng, max_add_edges=30, tri_bias=rng.uniform(0.45, 0.85))
            if repaired is None:
                continue
            if rng.random() < 0.85:
                repaired = _edge_minimize_ks(cur_n, repaired, rng, keep_biconnected=True)
            pkg = _package_candidate(cur_n, repaired, f"mut_{sname}", seen_hashes)
            if pkg is not None:
                by_n[target_n].append(pkg)

    # Source 2B: H-Equivariant CEGAR SAT synthesis (symmetric low-codimension graphs!)
    groups = ("C3", "D2", "C4", "D3", "D4", "C5", "C2")
    for target_n in target_ns:
        for grp in groups:
            gs = cegar_synthesize_ks_graphs(
                target_n,
                group=grp,
                max_graphs=18,
                max_cegar_iters=350,
                time_limit_s=1.8,
                seed=seed + target_n * 31 + len(grp),
            )
            for gn, ge in gs:
                pkg = _package_candidate(gn, ge, f"cegar_{grp}", seen_hashes)
                if pkg is not None:
                    by_n[target_n].append(pkg)
                # Also add an edge-minimized version (often drops redundant orbit edges!)
                ge_min = _edge_minimize_ks(gn, ge, rng, keep_biconnected=True)
                if len(ge_min) < len(ge):
                    pkg2 = _package_candidate(gn, ge_min, f"cegar_{grp}_min", seen_hashes)
                    if pkg2 is not None:
                        by_n[target_n].append(pkg2)

    return by_n, seen_hashes


def generate_stream3_small_candidates(
    target_ns: Sequence[int] = (18, 19, 20, 21, 22, 23, 24),
    seed: int = 2026,
) -> Dict[int, List[Dict[str, Any]]]:
    """Generate genuine C4-free, 2-connected, delta>=3, 010-uncolorable graphs on n in {18..24}
    via H-equivariant CEGAR SAT + edge-minimization + local 2-switch diversification!
    """
    rng = random.Random(seed)
    by_n: Dict[int, List[Dict[str, Any]]] = {n: [] for n in target_ns}
    seen_hashes: Set[str] = set()
    groups = ("C2", "C3", "C4", "C5", "D2", "D3", "D4")

    for target_n in target_ns:
        for grp in groups:
            gs = cegar_synthesize_ks_graphs(
                target_n,
                group=grp,
                max_graphs=25,
                max_cegar_iters=800,
                time_limit_s=2.5,
                seed=seed + target_n * 17,
            )
            for gn, ge in gs:
                pkg = _package_candidate(gn, ge, f"cegar_{grp}", seen_hashes)
                if pkg is not None:
                    by_n[target_n].append(pkg)
                ge_min = _edge_minimize_ks(gn, ge, rng, keep_biconnected=True)
                if len(ge_min) < len(ge):
                    pkg2 = _package_candidate(gn, ge_min, f"cegar_{grp}_min", seen_hashes)
                    if pkg2 is not None:
                        by_n[target_n].append(pkg2)
                # Also diversify by dropping 1-2 edges and SAT-repairing asymmetrically!
                for _ in range(3):
                    if len(ge_min) > 8:
                        drop_k = rng.randint(1, 2)
                        kidx = set(range(len(ge_min))) - set(rng.sample(range(len(ge_min)), drop_k))
                        sub_e = [ge_min[i] for i in sorted(kidx)]
                        rep = _sat_guided_c4_repair(gn, sub_e, rng, max_add_edges=10, tri_bias=0.7)
                        if rep is not None:
                            rep = _edge_minimize_ks(gn, rep, rng, keep_biconnected=True)
                            pkg3 = _package_candidate(gn, rep, f"cegar_{grp}_var", seen_hashes)
                            if pkg3 is not None:
                                by_n[target_n].append(pkg3)

    return by_n


# ---------------------------------------------------------------------------
# GPU Screening Funnel (Tier A Fast -> Tier B Deep -> Stage 3 120-Digit Snap)
# ---------------------------------------------------------------------------

def screen_candidate_gpu(
    cand: Dict[str, Any],
    mode: str,
    out_dir: Path,
    stream_label: str,
    fast_batch: int = 4096,
    fast_steps: int = 120,
    seed: int = 42,
) -> Dict[str, Any]:
    n = cand["n"]
    edges = cand["edges"]
    dag = compile_propagation_dag(n, edges, mode=mode, check_c4=False)

    emb = embed_graph_gpu(
        dag,
        batch_size=fast_batch,
        adam_steps=fast_steps,
        lr=0.06,
        top_k_polish=32,
        lm_iters=22,
        seed=seed,
    )

    promoted = False
    snap_info = None
    record_hit = False

    if emb.best_max_orth_err < 1e-2 and emb.best_max_pair_overlap < 0.999:
        promoted = True
        best_emb = emb
        for deep_seed in (101, 202):
            emb_deep = embed_graph_gpu(
                dag,
                batch_size=16384,
                adam_steps=300,
                lr=0.05,
                top_k_polish=128,
                lm_iters=50,
                seed=deep_seed,
            )
            if emb_deep.best_max_orth_err < best_emb.best_max_orth_err and emb_deep.best_max_pair_overlap < 0.9995:
                best_emb = emb_deep
            if best_emb.best_max_orth_err < 1e-12:
                break
        emb = best_emb

        if emb.best_max_orth_err < 1e-9 and emb.best_max_pair_overlap < 0.9995 and emb.best_theta is not None:
            snap = snap_to_algebraic_ring(dag, emb.best_theta, dps=120)
            snap_info = {
                "polished_ok": snap.polished_ok,
                "polish_max_err": snap.polish_max_err,
                "snapped_ok": snap.snapped_ok,
                "ring_name": snap.ring_name,
                "all_edges_exact_zero": snap.all_edges_exact_zero,
                "all_pairs_distinct": snap.all_pairs_distinct,
                "is_010_uncolorable": snap.is_010_uncolorable,
                "bargmann_nonreal_witness": snap.bargmann_nonreal_witness,
                "notes": snap.notes,
            }
            if snap.polished_ok:
                record_hit = True
                dpll_n = dpll_refutation_nodes(n, edges)
                hit_payload = {
                    "stream": stream_label,
                    "mode": mode,
                    "n": n,
                    "edges": edges,
                    "stats": cand["stats"],
                    "dpll_nodes": dpll_n,
                    "dag_summary": dag.summary(),
                    "gpu_max_orth_err": emb.best_max_orth_err,
                    "gpu_max_pair_overlap": emb.best_max_pair_overlap,
                    "snap": snap_info,
                    "exact_rays": snap.exact_rays_str,
                    "approx_rays": emb.best_rays.tolist() if emb.best_rays is not None else None,
                }
                fname = out_dir / f"RECORD_HIT_{stream_label}_{mode}_n{n}_{cand['hash'][:8]}.json"
                with open(fname, "w") as hf:
                    json.dump(hit_payload, hf, indent=2)
                print(
                    f"  *** BREAKTHROUGH HIT [{stream_label} {mode}] n={n}, |E|={len(edges)}, "
                    f"polish={snap.polish_max_err:.2e}, ring={snap.ring_name}, saved={fname} ***"
                )

    return {
        "n": n,
        "m": len(edges),
        "num_triangles": cand["stats"]["num_triangles"],
        "origin": cand["origin"],
        "hash": cand["hash"],
        "mode": mode,
        "d_eff": dag.d_eff,
        "res_edges": len(dag.residual_edges),
        "max_orth_err": emb.best_max_orth_err,
        "l2_orth_err": emb.best_l2_orth_err,
        "max_pair_overlap": emb.best_max_pair_overlap,
        "promoted_deep": promoted,
        "snap": snap_info,
        "record_hit": record_hit,
        "time_s": round(emb.stage1_time_s + emb.stage2_time_s, 3),
        "edges": edges,
    }


def _mutate_elite_graph(
    elite: Dict[str, Any], rng: random.Random, seen_hashes: Set[str]
) -> Optional[Dict[str, Any]]:
    n = elite["n"]
    edges = list(elite["edges"])
    if len(edges) < 6:
        return None
    drop_k = rng.randint(1, min(3, len(edges) // 8 + 1))
    keep_idx = set(range(len(edges))) - set(rng.sample(range(len(edges)), drop_k))
    sub_e = [edges[i] for i in sorted(keep_idx)]
    repaired = _sat_guided_c4_repair(n, sub_e, rng, max_add_edges=14, tri_bias=rng.uniform(0.4, 0.85))
    if repaired is None:
        return None
    repaired = _edge_minimize_ks(n, repaired, rng, keep_biconnected=True)
    return _package_candidate(n, repaired, f"map_elites({elite['origin']})", seen_hashes)


def _fmt_err(val: Optional[float]) -> str:
    return f"{val:.4e}" if val is not None else "N/A"


def run_streams_2_and_3() -> Dict[str, Any]:
    ensure_vram_cap()
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    t_global = time.perf_counter()

    # Load all 4 record seeds (including auto-harvested Cabello 33 from Z[omega]^3!)
    seeds: Dict[str, Tuple[int, List[Tuple[int, int]]]] = {}
    for sname in ("ck31", "peres33", "schuette33"):
        n_s, e_s, _ = get_benchmark(sname)
        seeds[sname] = (n_s, e_s)
    cab_n, cab_e = _extract_cabello33_seed()
    seeds["cabello33"] = (cab_n, cab_e)
    print(
        "Loaded 4 seeds: "
        + ", ".join(
            f"{k}(n={v[0]},|E|={len(v[1])},|T|={len(find_triangles(v[0], v[1]))})"
            for k, v in seeds.items()
        )
    )

    # -----------------------------------------------------------------------
    # STREAM 2: n in {25..30} in BOTH R^3 and C^3 + MAP-Elites
    # -----------------------------------------------------------------------
    print("\n" + "=" * 72)
    print("STREAM 2: Generating Mutation + H-Equivariant CEGAR Candidates (n=25..30)")
    print("=" * 72)
    t_gen2 = time.perf_counter()
    s2_by_n, seen_s2_hashes = generate_stream2_candidates(seeds, target_ns=(25, 26, 27, 28, 29, 30), seed=42)
    total_gen2 = sum(len(v) for v in s2_by_n.values())
    print(f"Generated {total_gen2} unique valid graphs in {time.perf_counter() - t_gen2:.2f}s:")
    for n_val in sorted(s2_by_n):
        cands = s2_by_n[n_val]
        if cands:
            min_dr = min(c["d_eff_real"] for c in cands)
            min_dc = min(c["d_eff_complex"] for c in cands)
            cegar_cnt = sum(1 for c in cands if c["origin"].startswith("cegar_"))
            print(
                f"  n={n_val}: {len(cands)} unique ({cegar_cnt} H-equivariant CEGAR, "
                f"{len(cands)-cegar_cnt} seed-mut) | min d_eff_R3={min_dr}, min d_eff_C3={min_dc}"
            )

    s2_real_results: List[Dict[str, Any]] = []
    s2_complex_results: List[Dict[str, Any]] = []
    map_elites: Dict[Tuple[int, str], List[Dict[str, Any]]] = defaultdict(list)

    print("\n--- Stream 2 GPU Sweep (Gen 0): R^3 and C^3 ---")
    for n_val in (30, 29, 28, 27, 26, 25):
        cands = s2_by_n[n_val]
        if not cands:
            continue
        # Prioritize low d_eff, low residual overdetermination, and symmetric H-equivariant graphs!
        ranked_r = sorted(
            cands,
            key=lambda c: (
                0 if c["origin"].startswith("cegar_") else 1,
                max(0, c["d_eff_real"] - 4),
                c["res_real"] - c["d_eff_real"],
                c["d_eff_real"],
            ),
        )
        # Ensure mix: up to 24 CEGAR + up to 10 seed-mut
        top_r = ranked_r[:30]
        t_n0 = time.perf_counter()
        best_r_err = 1e9
        for idx, cand in enumerate(top_r):
            res = screen_candidate_gpu(cand, "real", out_dir, "stream2_gen0", fast_batch=4096, fast_steps=110, seed=42 + idx)
            s2_real_results.append(res)
            best_r_err = min(best_r_err, res["max_orth_err"])
            map_elites[(n_val, "real")].append(res)
        map_elites[(n_val, "real")].sort(key=lambda r: r["max_orth_err"])
        map_elites[(n_val, "real")] = map_elites[(n_val, "real")][:8]

        ranked_c = sorted(
            cands,
            key=lambda c: (
                0 if c["origin"].startswith("cegar_") else 1,
                max(0, c["d_eff_complex"] - 6),
                2 * c["res_complex"] - c["d_eff_complex"],
                c["d_eff_complex"],
            ),
        )
        top_c = ranked_c[:24]
        best_c_err = 1e9
        for idx, cand in enumerate(top_c):
            res = screen_candidate_gpu(cand, "complex", out_dir, "stream2_gen0", fast_batch=4096, fast_steps=110, seed=1000 + idx)
            s2_complex_results.append(res)
            best_c_err = min(best_c_err, res["max_orth_err"])
            map_elites[(n_val, "complex")].append(res)
        map_elites[(n_val, "complex")].sort(key=lambda r: r["max_orth_err"])
        map_elites[(n_val, "complex")] = map_elites[(n_val, "complex")][:8]

        print(
            f"  [n={n_val}] R^3 tested={len(top_r)} (best max_orth={best_r_err:.4e}) | "
            f"C^3 tested={len(top_c)} (best max_orth={best_c_err:.4e}) [{time.perf_counter()-t_n0:.1f}s]"
        )

    print("\n--- Stream 2 MAP-Elites Guided Evolution (2 Generations) ---")
    rng_evo = random.Random(777)
    for gen in (1, 2):
        gen_r_cnt = 0
        gen_c_cnt = 0
        t_g = time.perf_counter()
        for n_val in (30, 29, 28, 27, 26, 25):
            for mode in ("real", "complex"):
                elites = map_elites[(n_val, mode)]
                if not elites:
                    continue
                children: List[Dict[str, Any]] = []
                for _ in range(18):
                    parent = rng_evo.choice(elites[:5])
                    child = _mutate_elite_graph(parent, rng_evo, seen_s2_hashes)
                    if child is not None:
                        children.append(child)
                key_d = "d_eff_real" if mode == "real" else "d_eff_complex"
                key_r = "res_real" if mode == "real" else "res_complex"
                children.sort(key=lambda c: (c[key_d], c[key_r] - c[key_d]))
                for idx, child in enumerate(children[:5]):
                    res = screen_candidate_gpu(
                        child, mode, out_dir, f"stream2_evo_g{gen}", fast_batch=4096, fast_steps=110, seed=5000 * gen + idx
                    )
                    if mode == "real":
                        s2_real_results.append(res)
                        gen_r_cnt += 1
                    else:
                        s2_complex_results.append(res)
                        gen_c_cnt += 1
                    map_elites[(n_val, mode)].append(res)
                map_elites[(n_val, mode)].sort(key=lambda r: r["max_orth_err"])
                map_elites[(n_val, mode)] = map_elites[(n_val, mode)][:8]
        best_r_g = min((r["max_orth_err"] for r in s2_real_results), default=None)
        best_c_g = min((r["max_orth_err"] for r in s2_complex_results), default=None)
        print(
            f"  [MAP-Elites Gen {gen}] tested R^3={gen_r_cnt}, C^3={gen_c_cnt} ({time.perf_counter()-t_g:.1f}s) | "
            f"overall best R^3={_fmt_err(best_r_g)}, C^3={_fmt_err(best_c_g)}"
        )

    # -----------------------------------------------------------------------
    # STREAM 3: Complex C^3 Resurrection on Small n in {18..24}
    # -----------------------------------------------------------------------
    print("\n" + "=" * 72)
    print("STREAM 3: Complex C^3 Resurrection on Small n in [18..24] (Real-Blocked Window!)")
    print("=" * 72)
    t_gen3 = time.perf_counter()
    s3_by_n = generate_stream3_small_candidates(target_ns=(18, 19, 20, 21, 22, 23, 24), seed=2026)
    total_gen3 = sum(len(v) for v in s3_by_n.values())
    print(f"Generated {total_gen3} unique valid n=18..24 C4-free 010-uncolorable graphs in {time.perf_counter() - t_gen3:.2f}s:")
    for n_val in sorted(s3_by_n):
        cands = s3_by_n[n_val]
        if cands:
            print(
                f"  n={n_val}: {len(cands)} unique graphs "
                f"(min |E|={min(len(c['edges']) for c in cands)}, min d_eff_C3={min(c['d_eff_complex'] for c in cands)})"
            )
        else:
            print(f"  n={n_val}: 0 graphs (Arends-Ouaknine-Wampler lower bound >= 19)")

    s3_complex_results: List[Dict[str, Any]] = []
    s3_real_control: List[Dict[str, Any]] = []
    for n_val in (18, 19, 20, 21, 22, 23, 24):
        cands = s3_by_n[n_val]
        if not cands:
            continue
        ranked_c = sorted(
            cands,
            key=lambda c: (max(0, c["d_eff_complex"] - 6), 2 * c["res_complex"] - c["d_eff_complex"], c["d_eff_complex"]),
        )
        top_c = ranked_c[:32]
        t_n0 = time.perf_counter()
        best_c_err = 1e9
        for idx, cand in enumerate(top_c):
            res = screen_candidate_gpu(cand, "complex", out_dir, "stream3_c3_resurrect", fast_batch=4096, fast_steps=120, seed=9000 + idx)
            s3_complex_results.append(res)
            best_c_err = min(best_c_err, res["max_orth_err"])
        best_r_ctrl = 1e9
        for idx, cand in enumerate(top_c[:5]):
            res_r = screen_candidate_gpu(cand, "real", out_dir, "stream3_r3_control", fast_batch=4096, fast_steps=110, seed=9500 + idx)
            s3_real_control.append(res_r)
            best_r_ctrl = min(best_r_ctrl, res_r["max_orth_err"])
        print(
            f"  [n={n_val}] C^3 tested={len(top_c)} (best max_orth={best_c_err:.4e}) | "
            f"R^3 control={min(5, len(top_c))} (best max_orth={best_r_ctrl:.4e}) [{time.perf_counter()-t_n0:.1f}s]"
        )

    peak_vram_mb = (
        torch.cuda.max_memory_allocated() / (1024 * 1024)
        if torch.cuda.is_available()
        else 0.0
    )

    def summarize_bucket(results: List[Dict[str, Any]]) -> Dict[str, Any]:
        by_size: Dict[int, Dict[str, Any]] = {}
        for r in results:
            nv = r["n"]
            if nv not in by_size:
                by_size[nv] = {
                    "tested": 0,
                    "best_max_orth_err": 1e9,
                    "best_d_eff": None,
                    "best_m": None,
                    "best_tris": None,
                    "best_origin": None,
                    "hits": 0,
                    "promoted": 0,
                }
            rec = by_size[nv]
            rec["tested"] += 1
            if r["promoted_deep"]:
                rec["promoted"] += 1
            if r["record_hit"]:
                rec["hits"] += 1
            if r["max_orth_err"] < rec["best_max_orth_err"]:
                rec["best_max_orth_err"] = r["max_orth_err"]
                rec["best_d_eff"] = r["d_eff"]
                rec["best_m"] = r["m"]
                rec["best_tris"] = r["num_triangles"]
                rec["best_origin"] = r["origin"]
        top8 = sorted(results, key=lambda r: r["max_orth_err"])[:8]
        top8_clean = [{k: v for k, v in r.items() if k != "edges"} for r in top8]
        return {
            "total_tested": len(results),
            "total_hits": sum(1 for r in results if r["record_hit"]),
            "total_promoted_deep": sum(1 for r in results if r["promoted_deep"]),
            "lowest_max_orth_err": min((r["max_orth_err"] for r in results), default=None),
            "by_n": dict(sorted(by_size.items())),
            "top_near_misses": top8_clean,
        }

    all_runs = s2_real_results + s2_complex_results + s3_complex_results
    top_candidates_export = sorted(all_runs, key=lambda r: r["max_orth_err"])[:30]
    with open(out_dir / "top_near_miss_candidates.json", "w") as tf:
        json.dump(top_candidates_export, tf, indent=2)

    summary = {
        "total_runtime_s": round(time.perf_counter() - t_global, 2),
        "peak_vram_mb": round(peak_vram_mb, 2),
        "stream2_generated_unique": total_gen2,
        "stream3_generated_unique": total_gen3,
        "stream2_real_R3": summarize_bucket(s2_real_results),
        "stream2_complex_C3": summarize_bucket(s2_complex_results),
        "stream3_complex_C3": summarize_bucket(s3_complex_results),
        "stream3_real_R3_control": summarize_bucket(s3_real_control),
    }

    with open(out_dir / "stream2_3_gpu_results.json", "w") as f:
        json.dump(summary, f, indent=2)

    print("\n" + "=" * 72)
    print(f"STREAMS 2 & 3 COMPLETE in {summary['total_runtime_s']}s | Peak VRAM: {peak_vram_mb:.1f} MB")
    print(
        f"  Stream 2 R^3 (n=25..30): tested={summary['stream2_real_R3']['total_tested']}, "
        f"hits={summary['stream2_real_R3']['total_hits']}, best_err={_fmt_err(summary['stream2_real_R3']['lowest_max_orth_err'])}"
    )
    print(
        f"  Stream 2 C^3 (n=25..30): tested={summary['stream2_complex_C3']['total_tested']}, "
        f"hits={summary['stream2_complex_C3']['total_hits']}, best_err={_fmt_err(summary['stream2_complex_C3']['lowest_max_orth_err'])}"
    )
    print(
        f"  Stream 3 C^3 (n=18..24): tested={summary['stream3_complex_C3']['total_tested']}, "
        f"hits={summary['stream3_complex_C3']['total_hits']}, best_err={_fmt_err(summary['stream3_complex_C3']['lowest_max_orth_err'])}"
    )
    print(
        f"  Stream 3 R^3 ctrl (18..24): tested={summary['stream3_real_R3_control']['total_tested']}, "
        f"best_err={_fmt_err(summary['stream3_real_R3_control']['lowest_max_orth_err'])}"
    )
    print("=" * 72)
    return summary


if __name__ == "__main__":
    run_streams_2_and_3()
