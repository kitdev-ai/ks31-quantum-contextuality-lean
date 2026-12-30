"""C4-free Cross-Product Propagation DAG Compiler for R^3 and C^3.

Compiles any C4-free graph G = (V, E) into a minimal-DOF straight-line
cross-product propagation program:
  - Frame triad (0 DOF) fixing SO(3) / U(3) gauge
  - Minimal seed rays ('orth1' or 'free') with exact U(1)^2 diagonal phase fixing in C^3
  - Forced cross-product steps v = p1 x p2 (R^3) or v = conj(p1 x p2) (C^3)
  - Residual orthogonality edges not automatically satisfied by construction
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Literal, Optional, Sequence, Set, Tuple

from .ks_utils import build_adj_list, canonical_edges, find_triangles, is_c4_free


@dataclass
class DAGStep:
    kind: Literal["frame", "seed_free_real", "seed_free_complex", "seed_orth1_real", "seed_orth1_complex", "cross"]
    vertex: int
    parents: Tuple[int, ...]  # () for frame/free, (u,) for orth1, (p1, p2) for cross
    param_slice: Tuple[int, int]  # [start, end) indices in theta vector
    axis_idx: int = -1  # 0, 1, 2 for frame steps
    orth_parents: bool = False  # True if p1 and p2 are adjacent in G (||p1 x p2|| == 1!)


@dataclass
class PropagationDAG:
    n: int
    mode: Literal["real", "complex"]
    d_eff: int
    steps: List[DAGStep]
    residual_edges: List[Tuple[int, int]]
    all_edges: List[Tuple[int, int]]
    frame: Tuple[int, ...]
    seed_vertices: List[int]
    max_depth: int
    num_non_orth_cross: int

    def summary(self) -> str:
        return (
            f"PropagationDAG(n={self.n}, mode={self.mode}, d_eff={self.d_eff}, "
            f"seeds={len(self.seed_vertices)}, cross={sum(1 for s in self.steps if s.kind=='cross')}, "
            f"res_edges={len(self.residual_edges)}/{len(self.all_edges)}, "
            f"max_depth={self.max_depth}, non_orth_cross={self.num_non_orth_cross})"
        )


def _closure_gain(
    n: int,
    adj: List[List[int]],
    known_init: Set[int],
    candidate: int,
) -> int:
    """Count how many vertices become known if we add `candidate` and close under >=2 known neighbors."""
    known = set(known_init)
    known.add(candidate)
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if v not in known:
                cnt = 0
                for u in adj[v]:
                    if u in known:
                        cnt += 1
                        if cnt >= 2:
                            known.add(v)
                            changed = True
                            break
    return len(known) - len(known_init)


def _compile_from_initial(
    n: int,
    edges: List[Tuple[int, int]],
    adj: List[List[int]],
    edge_set: Set[Tuple[int, int]],
    initial_frame: Tuple[int, ...],
    mode: Literal["real", "complex"],
    prefer_free_first: bool = False,
) -> PropagationDAG:
    steps: List[DAGStep] = []
    known: Set[int] = set()
    depth: Dict[int, int] = {}
    dag_edges: Set[Tuple[int, int]] = set()
    seed_vertices: List[int] = []
    param_cursor = 0
    non_orth_cross = 0

    def norm_e(a: int, b: int) -> Tuple[int, int]:
        return (a, b) if a < b else (b, a)

    # 1. Place frame vertices
    if len(initial_frame) == 3:
        t0, t1, t2 = initial_frame
        for idx, v in enumerate((t0, t1, t2)):
            steps.append(DAGStep("frame", v, (), (0, 0), axis_idx=idx))
            known.add(v)
            depth[v] = 0
        dag_edges.add(norm_e(t0, t1))
        dag_edges.add(norm_e(t0, t2))
        dag_edges.add(norm_e(t1, t2))
        # In C^3, fixing (e1, e2, e3) leaves 2 diagonal U(1) phases that can make
        # the first interior seed ray REAL (or 1st orth1 seed on a frame axis REAL).
        free_diag_phases = 2 if mode == "complex" else 0
    elif len(initial_frame) == 2:
        t0, t1 = initial_frame
        for idx, v in enumerate((t0, t1)):
            steps.append(DAGStep("frame", v, (), (0, 0), axis_idx=idx))
            known.add(v)
            depth[v] = 0
        dag_edges.add(norm_e(t0, t1))
        free_diag_phases = 2 if mode == "complex" else 0
    else:
        v0 = initial_frame[0]
        steps.append(DAGStep("frame", v0, (), (0, 0), axis_idx=0))
        known.add(v0)
        depth[v0] = 0
        free_diag_phases = 0

    frame_set = set(initial_frame)

    def close_cross_products() -> None:
        nonlocal non_orth_cross
        changed = True
        while changed:
            changed = False
            # Pick forced vertices in order of: (has orthogonal parent pair, lowest max parent depth, highest degree)
            candidates = []
            for v in range(n):
                if v in known:
                    continue
                kn = [u for u in adj[v] if u in known]
                if len(kn) >= 2:
                    # Prefer an orthogonal pair (p1, p2) in E so ||p1 x p2|| == 1 identically!
                    best_pair = None
                    best_key = None
                    for i in range(len(kn)):
                        for j in range(i + 1, len(kn)):
                            p1, p2 = kn[i], kn[j]
                            is_orth = norm_e(p1, p2) in edge_set
                            key = (0 if is_orth else 1, max(depth[p1], depth[p2]), depth[p1] + depth[p2])
                            if best_key is None or key < best_key:
                                best_key = key
                                best_pair = (p1, p2, is_orth)
                    assert best_pair is not None
                    p1, p2, is_orth = best_pair
                    candidates.append((best_key, -len(adj[v]), v, p1, p2, is_orth))
            if candidates:
                candidates.sort()
                _, _, v, p1, p2, is_orth = candidates[0]
                steps.append(DAGStep("cross", v, (p1, p2), (param_cursor, param_cursor), orth_parents=is_orth))
                known.add(v)
                depth[v] = max(depth[p1], depth[p2]) + 1
                dag_edges.add(norm_e(v, p1))
                dag_edges.add(norm_e(v, p2))
                if not is_orth:
                    non_orth_cross += 1
                changed = True

    close_cross_products()

    # 2. Greedy minimum-DOF seeding
    while len(known) < n:
        best_v = -1
        best_score = -1.0
        best_info = None
        for v in range(n):
            if v in known:
                continue
            kn = [u for u in adj[v] if u in known]
            assert len(kn) <= 1, "Closure invariant violated"
            gain = _closure_gain(n, adj, known, v)
            if len(kn) == 1:
                u = kn[0]
                if mode == "real":
                    cost = 1
                    kind: Literal["seed_orth1_real", "seed_orth1_complex"] = "seed_orth1_real"
                    uses_phases = 0
                else:
                    # If u is a frame axis and we still have both diagonal phases unused,
                    # we can gauge-fix the relative phase between the other 2 frame axes to 0 (cost=1, real)!
                    if free_diag_phases == 2 and u in frame_set and len(initial_frame) == 3:
                        cost = 1
                        kind = "seed_orth1_real"
                        uses_phases = 2  # conservatively retire diagonal phases after first use
                    else:
                        cost = 2
                        kind = "seed_orth1_complex"
                        uses_phases = 0
                parents = (u,)
            else:
                if mode == "real":
                    cost = 2
                    kind = "seed_free_real"  # type: ignore[assignment]
                    uses_phases = 0
                else:
                    if free_diag_phases == 2 and len(initial_frame) == 3:
                        # Exact U(1)^2 diagonal phase gauge fixing: maps any (z1,z2,z3) to (|z1|,|z2|,|z3|) in R^3!
                        cost = 2
                        kind = "seed_free_real"  # type: ignore[assignment]
                        uses_phases = 2
                    else:
                        cost = 4
                        kind = "seed_free_complex"  # type: ignore[assignment]
                        uses_phases = 0
                parents = ()

            # Slight tie-breaker preferring higher gain, higher degree, and optionally free first
            bonus = 0.01 * len(adj[v])
            if prefer_free_first and len(seed_vertices) == 0 and len(kn) == 0:
                bonus += 0.5
            score = (gain + bonus) / cost
            if score > best_score:
                best_score = score
                best_v = v
                best_info = (kind, parents, cost, uses_phases)

        assert best_v != -1 and best_info is not None
        kind, parents, cost, uses_phases = best_info
        steps.append(DAGStep(kind, best_v, parents, (param_cursor, param_cursor + cost)))
        param_cursor += cost
        free_diag_phases = max(0, free_diag_phases - uses_phases)
        known.add(best_v)
        depth[best_v] = (depth[parents[0]] + 1) if parents else 0
        if parents:
            dag_edges.add(norm_e(best_v, parents[0]))
        seed_vertices.append(best_v)
        close_cross_products()

    residual_edges = [e for e in edges if e not in dag_edges]
    max_d = max(depth.values()) if depth else 0
    return PropagationDAG(
        n=n,
        mode=mode,
        d_eff=param_cursor,
        steps=steps,
        residual_edges=residual_edges,
        all_edges=edges,
        frame=initial_frame,
        seed_vertices=seed_vertices,
        max_depth=max_d,
        num_non_orth_cross=non_orth_cross,
    )


def compile_propagation_dag(
    n: int,
    edges: Sequence[Tuple[int, int]],
    mode: Literal["real", "complex"] = "real",
    check_c4: bool = True,
) -> PropagationDAG:
    """Compile a C4-free graph into the minimum-DOF Cross-Product Propagation DAG.

    Tests all triangles as gauge-fixed frames (both standard greedy and free-seed-first
    heuristics) and returns the DAG with smallest (d_eff, num_non_orth_cross, max_depth).
    """
    c_edges = canonical_edges(edges)
    if check_c4 and not is_c4_free(n, c_edges):
        raise ValueError("Graph is not C4-free; cross-product DAG requires C4-freeness.")
    adj = build_adj_list(n, c_edges)
    edge_set = set(c_edges)
    tris = find_triangles(n, c_edges)

    best_dag: Optional[PropagationDAG] = None
    best_key = None

    initial_frames: List[Tuple[int, ...]]
    if tris:
        initial_frames = tris
    elif c_edges:
        # Fallback: highest-degree edge
        initial_frames = [max(c_edges, key=lambda e: len(adj[e[0]]) + len(adj[e[1]]))]
    else:
        initial_frames = [(0,)]

    for frame in initial_frames:
        for prefer_free in (False, True):
            dag = _compile_from_initial(n, c_edges, adj, edge_set, frame, mode, prefer_free_first=prefer_free)
            key = (dag.d_eff, dag.num_non_orth_cross, dag.max_depth, -len(dag.residual_edges))
            if best_key is None or key < best_key:
                best_key = key
                best_dag = dag

    assert best_dag is not None
    return best_dag
