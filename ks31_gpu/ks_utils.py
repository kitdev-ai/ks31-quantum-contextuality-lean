"""Core KS graph utilities, benchmark definitions, 010-colorability SAT/DPLL, and structural checks."""
from __future__ import annotations

import itertools
import math
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import networkx as nx
import numpy as np
from pysat.solvers import Solver


def build_adj_list(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return [sorted(s) for s in adj]


def build_adj_masks(n: int, edges: Sequence[Tuple[int, int]]) -> List[int]:
    masks = [0] * n
    for u, v in edges:
        if u != v:
            masks[u] |= 1 << v
            masks[v] |= 1 << u
    return masks


def canonical_edges(edges: Iterable[Tuple[int, int]]) -> List[Tuple[int, int]]:
    s = set()
    for u, v in edges:
        if u != v:
            s.add((u, v) if u < v else (v, u))
    return sorted(s)


def find_triangles(n: int, edges: Sequence[Tuple[int, int]]) -> List[Tuple[int, int, int]]:
    masks = build_adj_masks(n, edges)
    tris: List[Tuple[int, int, int]] = []
    for u in range(n):
        nu = masks[u] >> (u + 1)
        v = u + 1
        while nu:
            lsb = nu & -nu
            off = lsb.bit_length() - 1
            v_idx = v + off
            common = (masks[u] & masks[v_idx]) >> (v_idx + 1)
            w_base = v_idx + 1
            while common:
                clsb = common & -common
                w_idx = w_base + clsb.bit_length() - 1
                tris.append((u, v_idx, w_idx))
                common ^= clsb
            nu ^= lsb
    return tris


def is_c4_free(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    """Exact O(n^2) bitmask check: G is C4-free iff every pair of distinct vertices shares <= 1 neighbor."""
    masks = build_adj_masks(n, edges)
    for u in range(n):
        mu = masks[u]
        for v in range(u + 1, n):
            if (mu & masks[v]).bit_count() >= 2:
                return False
    return True


def count_c4(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    masks = build_adj_masks(n, edges)
    total = 0
    for u in range(n):
        mu = masks[u]
        for v in range(u + 1, n):
            c = (mu & masks[v]).bit_count()
            if c >= 2:
                total += c * (c - 1) // 2
    return total // 2


def graph_stats(n: int, edges: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    edges = canonical_edges(edges)
    tris = find_triangles(n, edges)
    adj = build_adj_list(n, edges)
    degs = [len(a) for a in adj]
    tri_edges = set()
    in_tri = [False] * n
    for a, b, c in tris:
        in_tri[a] = in_tri[b] = in_tri[c] = True
        tri_edges.add((a, b))
        tri_edges.add((a, c))
        tri_edges.add((b, c))
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    connected = nx.is_connected(G) if n > 0 else True
    biconnected = nx.is_biconnected(G) if n >= 3 else connected
    return {
        "n": n,
        "m": len(edges),
        "num_triangles": len(tris),
        "num_tri_edges": len(tri_edges),
        "num_non_tri_edges": len(edges) - len(tri_edges),
        "c4_free": is_c4_free(n, edges),
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "all_in_triangle": all(in_tri),
        "connected": connected,
        "biconnected": biconnected,
    }


def is_010_colorable(
    n: int,
    edges: Sequence[Tuple[int, int]],
    triangles: Optional[Sequence[Tuple[int, int, int]]] = None,
    solver_name: str = "cadical195",
) -> Tuple[bool, Optional[List[int]]]:
    """Check 010-colorability using PySAT.

    Variable i+1 = True iff vertex i is colored 1.
    Exclusivity: for every edge (u, v), (-(u+1) OR -(v+1)).
    Completeness: for every triangle (a, b, c), ((a+1) OR (b+1) OR (c+1)).
    """
    if triangles is None:
        triangles = find_triangles(n, edges)
    if not triangles:
        return True, [0] * n
    clauses: List[List[int]] = []
    for u, v in edges:
        if u != v:
            clauses.append([-(u + 1), -(v + 1)])
    for a, b, c in triangles:
        clauses.append([a + 1, b + 1, c + 1])
    with Solver(name=solver_name, bootstrap_with=clauses) as solver:
        sat = solver.solve()
        if sat:
            model = solver.get_model()
            col = [0] * n
            for lit in model:
                v = abs(lit) - 1
                if 0 <= v < n:
                    col[v] = 1 if lit > 0 else 0
            return True, col
        return False, None


def is_vertex_critical_uncolorable(
    n: int, edges: Sequence[Tuple[int, int]], triangles: Optional[Sequence[Tuple[int, int, int]]] = None
) -> bool:
    """Return True iff G is 010-uncolorable and deleting ANY single vertex makes it 010-colorable."""
    if triangles is None:
        triangles = find_triangles(n, edges)
    sat, _ = is_010_colorable(n, edges, triangles)
    if sat:
        return False
    for v in range(n):
        sub_e = [(a, b) for (a, b) in edges if a != v and b != v]
        sub_t = [(a, b, c) for (a, b, c) in triangles if a != v and b != v and c != v]
        sub_sat, _ = is_010_colorable(n, sub_e, sub_t)
        if not sub_sat:
            return False
    return True


def dpll_refutation_nodes(
    n: int,
    edges: Sequence[Tuple[int, int]],
    triangles: Optional[Sequence[Tuple[int, int, int]]] = None,
) -> Optional[int]:
    """Compute a small DPLL unit-propagating 010-refutation tree node count.
    Returns None if colorable, else number of branch nodes + leaves.
    """
    if triangles is None:
        triangles = find_triangles(n, edges)
    adj = build_adj_list(n, edges)
    v_tris: List[List[Tuple[int, int, int]]] = [[] for _ in range(n)]
    for t in triangles:
        for x in t:
            v_tris[x].append(t)

    def propagate(assign: List[int]) -> Optional[bool]:
        # Returns False on conflict, True if consistent
        queue = [i for i in range(n) if assign[i] != -1]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            val = assign[u]
            if val == 1:
                for w in adj[u]:
                    if assign[w] == 1:
                        return False
                    if assign[w] == -1:
                        assign[w] = 0
                        queue.append(w)
            else:
                for a, b, c in v_tris[u]:
                    va, vb, vc = assign[a], assign[b], assign[c]
                    if va == 0 and vb == 0 and vc == 0:
                        return False
                    if va == 0 and vb == 0 and vc == -1:
                        assign[c] = 1
                        queue.append(c)
                    elif va == 0 and vc == 0 and vb == -1:
                        assign[b] = 1
                        queue.append(b)
                    elif vb == 0 and vc == 0 and va == -1:
                        assign[a] = 1
                        queue.append(a)
        return True

    # Score vertices by triangle participation + degree
    order_score = [len(v_tris[i]) * 3 + len(adj[i]) for i in range(n)]

    def search(assign: List[int]) -> Optional[int]:
        a1 = assign[:]
        if not propagate(a1):
            return 1
        # Check if all triangles satisfied
        unassigned = [i for i in range(n) if a1[i] == -1]
        if not unassigned:
            return None
        # Pick unassigned vertex appearing in an unsatisfied triangle with highest score
        best_v = -1
        best_s = -1
        for a, b, c in triangles:
            if a1[a] == 1 or a1[b] == 1 or a1[c] == 1:
                continue
            for x in (a, b, c):
                if a1[x] == -1:
                    s = order_score[x] + (10 if (a1[a] == 0 or a1[b] == 0 or a1[c] == 0) else 0)
                    if s > best_s:
                        best_s = s
                        best_v = x
        if best_v == -1:
            return None
        b_true = a1[:]
        b_true[best_v] = 1
        r1 = search(b_true)
        if r1 is None:
            return None
        b_false = a1[:]
        b_false[best_v] = 0
        r0 = search(b_false)
        if r0 is None:
            return None
        return 1 + r1 + r0

    return search([-1] * n)


def wl_graph_hash(n: int, edges: Sequence[Tuple[int, int]]) -> str:
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    return nx.weisfeiler_lehman_graph_hash(G, iterations=4)


# ---------------------------------------------------------------------------
# Machine-Verified Benchmark Coordinate Sets (Section 2 of Blueprint)
# ---------------------------------------------------------------------------

def ck31_rays() -> np.ndarray:
    """Conway-Kochen 31 rays in Z^3 (exact integer array, shape (31, 3))."""
    rays = [
        (0, 0, 1), (0, 1, 0), (1, 0, 0),
        (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0),
        (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
        (0, 1, -2), (0, 2, 1), (1, -2, 0), (1, 2, 0), (1, 0, -2),
        (1, 0, 2), (2, -1, 0), (2, 0, -1), (2, 0, 1), (2, 1, 0),
        (1, -2, -1), (1, -1, 2), (1, 1, -2), (1, 2, 1),
        (2, -1, -1), (2, -1, 1), (2, 1, -1), (2, 1, 1),
    ]
    return np.array(rays, dtype=np.int64)


def peres33_rays() -> np.ndarray:
    """Peres 33 rays in Z[sqrt(2)]^3 (float64 array, shape (33, 3))."""
    s2 = math.sqrt(2.0)
    rays = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0),
        (0, 1, s2), (0, 1, -s2), (0, s2, 1), (0, s2, -1),
        (1, 0, s2), (1, 0, -s2), (s2, 0, 1), (s2, 0, -1),
        (1, s2, 0), (1, -s2, 0), (s2, 1, 0), (s2, -1, 0),
        (1, 1, s2), (1, 1, -s2), (1, -1, s2), (1, -1, -s2),
        (1, s2, 1), (1, s2, -1), (1, -s2, 1), (1, -s2, -1),
        (s2, 1, 1), (s2, 1, -1), (s2, -1, 1), (s2, -1, -1),
    ]
    return np.array(rays, dtype=np.float64)


def penrose33_rays() -> np.ndarray:
    """Penrose 33 (Gould-Aravind) rays in Z[i, sqrt(2)]^3 (complex128, shape (33, 3))."""
    s2 = math.sqrt(2.0)
    I = 1j
    rays = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (0, 1, 1), (0, 1, -1), (1, I, 0), (1, -I, 0), (1, 0, I), (1, 0, -I),
        (0, s2, I), (0, s2, -I), (0, 1, I * s2), (0, 1, -I * s2),
        (s2, 0, 1), (s2, 0, -1), (1, 0, s2), (1, 0, -s2),
        (1, s2, 0), (1, -s2, 0), (s2, 1, 0), (s2, -1, 0),
        (1, I, s2), (1, I, -s2), (1, -I, s2), (1, -I, -s2),
        (s2, 1, 1), (s2, 1, -1), (s2, -1, 1), (s2, -1, -1),
        (1, s2, I), (1, s2, -I), (1, -s2, I), (1, -s2, -I),
    ]
    return np.array(rays, dtype=np.complex128)


def schuette33_rays() -> np.ndarray:
    """Schuette 33 (Bub 1996) rays in Z^3 (exact integer array, shape (33, 3))."""
    # 37-ray norm^2 <= 6 cube minus (0,1,-2), (0,1,2), (0,2,-1), (0,2,1)
    omit = {(0, 1, -2), (0, 1, 2), (0, 2, -1), (0, 2, 1)}
    seen = set()
    rays = []
    for x in range(-2, 3):
        for y in range(-2, 3):
            for z in range(-2, 3):
                if x == 0 and y == 0 and z == 0:
                    continue
                if x * x + y * y + z * z > 6:
                    continue
                g = math.gcd(math.gcd(abs(x), abs(y)), abs(z))
                v = (x // g, y // g, z // g)
                # Canonical projective sign: first nonzero > 0
                for c in v:
                    if c != 0:
                        if c < 0:
                            v = (-v[0], -v[1], -v[2])
                        break
                if v not in seen and v not in omit:
                    seen.add(v)
                    rays.append(v)
    return np.array(sorted(rays), dtype=np.int64)


def orthogonality_graph_from_rays(rays: np.ndarray, tol: float = 1e-9) -> Tuple[int, List[Tuple[int, int]]]:
    """Compute orthogonality graph edges from real or complex rays using Hermitian inner product."""
    n = rays.shape[0]
    gram = np.conj(rays) @ rays.T
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            if abs(gram[i, j]) < tol:
                edges.append((i, j))
    return n, edges


def get_benchmark(name: str) -> Tuple[int, List[Tuple[int, int]], np.ndarray]:
    name_l = name.lower()
    if name_l in ("ck31", "conway-kochen-31"):
        rays = ck31_rays()
    elif name_l in ("peres33", "peres-33"):
        rays = peres33_rays()
    elif name_l in ("penrose33", "penrose-33"):
        rays = penrose33_rays()
    elif name_l in ("schuette33", "schutte33", "bub33"):
        rays = schuette33_rays()
    else:
        raise ValueError(f"Unknown benchmark: {name}")
    n, edges = orthogonality_graph_from_rays(rays)
    return n, edges, rays
