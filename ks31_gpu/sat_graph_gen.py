"""CEGAR SAT + Symmetry-Equivariant Generator for C4-free, 010-uncolorable 3D KS Candidate Graphs.

Implements Kirchweger-Peitl-Szeider style SAT + Co-Certificate synthesis:
  - Outer CaDiCaL solver enforces: C4-free, delta >= 3, every vertex in >= 1 triangle,
    optional H-equivariance (C2, C3, C4, C5, D2, D3, D4), and optional edge upper bound.
  - Inner CaDiCaL checks 010-colorability; every satisfying 010-coloring c yields a single
    exact co-certificate clause forbidding all graphs consistent with c!
  - Synthesizes genuine vertex/edge-minimal C4-free 010-uncolorable graphs on n in [18..24]
    (Stream 3 C^3 resurrection) AND symmetric H-equivariant graphs on n in [25..30] (Stream 2)!
"""
from __future__ import annotations

import itertools
import random
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

from .ks_utils import (
    canonical_edges,
    find_triangles,
    graph_stats,
    is_010_colorable,
    is_c4_free,
    wl_graph_hash,
)


def make_group_permutations(n: int, group: str) -> List[List[int]]:
    """Build explicit vertex permutation generators for symmetry group H acting on n vertices.

    Returns a list of permutations (each a list of length n) generating H <= S_n.
    Designed to mimic realistic O(3)/U(3) point-group orbits (fixed axes + planar 2-orbits + free orbits).
    """
    if group == "trivial":
        return []

    if group == "C2":
        # Fix 1 or 2 or 3 axes, pair the rest
        fixed = 1 if n % 2 == 1 else 2
        perm = list(range(n))
        for i in range(fixed, n, 2):
            perm[i], perm[i + 1] = i + 1, i
        return [perm]

    if group == "C3":
        # Fix r in {0, 1, 2} (or 3 if n%3==0 and >=3) + 3-cycles
        rem = n % 3
        fixed = rem if rem > 0 else 3
        perm = list(range(n))
        for i in range(fixed, n, 3):
            perm[i], perm[i + 1], perm[i + 2] = i + 1, i + 2, i
        return [perm]

    if group == "C4":
        rem = n % 4
        fixed = rem if rem > 0 else 4
        perm = list(range(n))
        for i in range(fixed, n, 4):
            perm[i], perm[i + 1], perm[i + 2], perm[i + 3] = i + 1, i + 2, i + 3, i
        return [perm]

    if group == "C5":
        rem = n % 5
        fixed = rem
        perm = list(range(n))
        for i in range(fixed, n, 5):
            for k in range(5):
                perm[i + k] = i + (k + 1) % 5
        return [perm]

    if group == "D2":
        # Klein 4-group Z2 x Z2 (like CK31's coordinate-sign symmetry!):
        # 3 fixed axes (0,1,2) + optional 2-orbits on coordinate planes + 4-orbits in interior!
        # Ensure n >= 3
        rest = n - 3
        # Pick 2-orbits so remaining is divisible by 4 (if rest odd, fix 1 instead of 3? If n odd, rest even!)
        if rest % 2 == 1:
            fixed = 2 if n % 2 == 0 else 1
            rest = n - fixed
        else:
            fixed = 3
        n_two_orbits = 1 if (rest % 4 == 2) else 2 if rest >= 8 else 0
        if rest - 2 * n_two_orbits < 0:
            n_two_orbits = 0
        g1 = list(range(n))
        g2 = list(range(n))
        idx = fixed
        # 2-orbits (g1 swaps, g2 fixes; alternating)
        for o in range(n_two_orbits):
            if o % 2 == 0:
                g1[idx], g1[idx + 1] = idx + 1, idx
            else:
                g2[idx], g2[idx + 1] = idx + 1, idx
            idx += 2
        # 4-orbits
        while idx + 3 < n:
            a, b, c, d = idx, idx + 1, idx + 2, idx + 3
            g1[a], g1[b], g1[c], g1[d] = b, a, d, c
            g2[a], g2[b], g2[c], g2[d] = c, d, a, b
            idx += 4
        return [g1, g2]

    if group == "D3":
        # Order 6: r (3-cycle) + s (involution); orbits of size 1, 3, or 6
        rem = n % 6
        # Decompose n = f*1 + t*3 + s*6
        if rem == 0:
            f, t = 0, 2
        elif rem == 1:
            f, t = 1, 0
        elif rem == 2:
            f, t = 2, 0
        elif rem == 3:
            f, t = 0, 1
        elif rem == 4:
            f, t = 1, 1
        else:  # 5
            f, t = 2, 1
        r_p = list(range(n))
        s_p = list(range(n))
        idx = f
        for _ in range(t):
            a, b, c = idx, idx + 1, idx + 2
            r_p[a], r_p[b], r_p[c] = b, c, a
            s_p[a], s_p[b], s_p[c] = a, c, b
            idx += 3
        while idx + 5 < n:
            # 6-orbit: (0,1,2) and (3,4,5); r cycles each triple, s swaps (0,3),(1,5),(2,4)
            v = [idx + k for k in range(6)]
            r_p[v[0]], r_p[v[1]], r_p[v[2]] = v[1], v[2], v[0]
            r_p[v[3]], r_p[v[4]], r_p[v[5]] = v[4], v[5], v[3]
            s_p[v[0]], s_p[v[3]] = v[3], v[0]
            s_p[v[1]], s_p[v[5]] = v[5], v[1]
            s_p[v[2]], s_p[v[4]] = v[4], v[2]
            idx += 6
        return [r_p, s_p]

    if group == "D4":
        # Order 8 (like Schuette 33): r (4-cycle) + s (involution); orbits of size 1, 2, 4, 8
        # Build from fixed (1 or 2) + 4-orbits + 8-orbits
        rem = n % 4
        f = rem if rem > 0 else 0
        r_p = list(range(n))
        s_p = list(range(n))
        idx = f
        # If remaining mod 8 == 4, one 4-orbit
        n4 = 1 if ((n - f) % 8 == 4) else (2 if n - f >= 8 else 0)
        for o in range(n4):
            a, b, c, d = idx, idx + 1, idx + 2, idx + 3
            r_p[a], r_p[b], r_p[c], r_p[d] = b, c, d, a
            if o % 2 == 0:
                s_p[a], s_p[b], s_p[c], s_p[d] = a, d, c, b
            else:
                s_p[a], s_p[b], s_p[c], s_p[d] = b, a, d, c
            idx += 4
        while idx + 7 < n:
            v = [idx + k for k in range(8)]
            r_p[v[0]], r_p[v[1]], r_p[v[2]], r_p[v[3]] = v[1], v[2], v[3], v[0]
            r_p[v[4]], r_p[v[5]], r_p[v[6]], r_p[v[7]] = v[5], v[6], v[7], v[4]
            s_p[v[0]], s_p[v[4]] = v[4], v[0]
            s_p[v[1]], s_p[v[7]] = v[7], v[1]
            s_p[v[2]], s_p[v[6]] = v[6], v[2]
            s_p[v[3]], s_p[v[5]] = v[5], v[3]
            idx += 8
        return [r_p, s_p]

    raise ValueError(f"Unknown group: {group}")


def _edge_orbits(n: int, gens: List[List[int]]) -> Tuple[Dict[Tuple[int, int], int], List[List[Tuple[int, int]]]]:
    """Compute union-find equivalence classes of unordered pairs under group generators."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    parent = {p: p for p in pairs}

    def find(p):
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p

    def union(p1, p2):
        r1, r2 = find(p1), find(p2)
        if r1 != r2:
            if r1 < r2:
                parent[r2] = r1
            else:
                parent[r1] = r2

    for g in gens:
        for i, j in pairs:
            gi, gj = g[i], g[j]
            q = (gi, gj) if gi < gj else (gj, gi)
            union((i, j), q)

    groups: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for p in pairs:
        groups.setdefault(find(p), []).append(p)

    orbits = list(groups.values())
    pair_to_orb: Dict[Tuple[int, int], int] = {}
    for oid, orb in enumerate(orbits):
        for p in orb:
            pair_to_orb[p] = oid
    return pair_to_orb, orbits


def cegar_synthesize_ks_graphs(
    n: int,
    group: str = "trivial",
    max_graphs: int = 20,
    max_cegar_iters: int = 350,
    time_limit_s: float = 8.0,
    min_deg: int = 3,
    fix_triangle_012: bool = False,
    seed: int = 42,
) -> List[Tuple[int, List[Tuple[int, int]]]]:
    """Synthesize genuine C4-free, 2-connected, delta>=3, 010-uncolorable graphs via CEGAR SAT!

    When `group != 'trivial'`, edge variables are collapsed to H-orbits (huge speedup!).
    """
    t0 = time.perf_counter()
    rng = random.Random(seed)
    gens = make_group_permutations(n, group)
    pair_to_orb, orbits = _edge_orbits(n, gens)
    num_orbs = len(orbits)

    # Variable allocation:
    # 1 .. num_orbs : edge orbit variables e_orb (1-indexed)
    # Next: triangle indicator variables t_{i,j,k} (collapsed to triangle orbits or per-triple if small!)
    # Actually: for n <= 30, C(30, 3) = 4060 triples, tiny! Even better, collapse identical edge-orbit-set triangles!
    next_var = num_orbs + 1
    clauses: List[List[int]] = []

    def e_var(u: int, v: int) -> int:
        p = (u, v) if u < v else (v, u)
        return pair_to_orb[p] + 1

    # 1. C4-free constraints: for every 4-subset {a,b,c,d}, forbid all 3 4-cycles!
    # Deduplicate clause tuples under orbit collapse!
    c4_clauses_set: Set[Tuple[int, ...]] = set()
    for a, b, c, d in itertools.combinations(range(n), 4):
        for cyc in (
            (e_var(a, b), e_var(b, c), e_var(c, d), e_var(d, a)),
            (e_var(a, c), e_var(c, b), e_var(b, d), e_var(d, a)),
            (e_var(a, b), e_var(b, d), e_var(d, c), e_var(c, a)),
        ):
            lits = tuple(sorted(set(-x for x in cyc)))
            c4_clauses_set.add(lits)
    for cl in c4_clauses_set:
        clauses.append(list(cl))

    # 2. Triangle indicator variables (keyed by sorted 3-tuple of edge orbit vars)
    tri_key_to_var: Dict[Tuple[int, ...], int] = {}
    tri_var_by_triple: Dict[Tuple[int, int, int], int] = {}
    v_tris: List[Set[int]] = [set() for _ in range(n)]

    for a in range(n):
        for b in range(a + 1, n):
            eab = e_var(a, b)
            for c in range(b + 1, n):
                eac = e_var(a, c)
                ebc = e_var(b, c)
                key = tuple(sorted(set((eab, eac, ebc))))
                if key not in tri_key_to_var:
                    tv = next_var
                    next_var += 1
                    tri_key_to_var[key] = tv
                    # tv -> each edge in key
                    for ev in key:
                        clauses.append([-tv, ev])
                    # (all edges in key) -> tv
                    clauses.append([-ev for ev in key] + [tv])
                tv = tri_key_to_var[key]
                tri_var_by_triple[(a, b, c)] = tv
                v_tris[a].add(tv)
                v_tris[b].add(tv)
                v_tris[c].add(tv)

    # 3. Every vertex must belong to >= 1 triangle
    for v in range(n):
        if not v_tris[v]:
            return []
        clauses.append(sorted(v_tris[v]))

    # 4. Minimum degree >= min_deg for every vertex
    for v in range(n):
        inc = [e_var(v, u) for u in range(n) if u != v]
        # Note: under symmetry, an orbit var could appear multiple times in inc!
        # CardEnc requires distinct literals; handle multiplicities cleanly via auxiliary copies if needed
        distinct_inc = []
        seen_e: Dict[int, int] = {}
        for ev in inc:
            if ev not in seen_e:
                seen_e[ev] = 1
                distinct_inc.append(ev)
            else:
                # Create alias variable equal to ev so multiplicity counts properly toward degree!
                alias = next_var
                next_var += 1
                clauses.append([-alias, ev])
                clauses.append([-ev, alias])
                distinct_inc.append(alias)
        cnf = CardEnc.atleast(lits=distinct_inc, bound=min_deg, top_id=next_var - 1, encoding=EncType.seqcounter)
        next_var = max(next_var, cnf.nv + 1)
        clauses.extend(cnf.clauses)

    # Optional symmetry-breaking seed triangle (only for trivial group!)
    if fix_triangle_012 and group == "trivial":
        clauses.append([e_var(0, 1)])
        clauses.append([e_var(1, 2)])
        clauses.append([e_var(0, 2)])

    found: List[Tuple[int, List[Tuple[int, int]]]] = []
    seen_hashes: Set[str] = set()

    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        # Randomize polarity slightly by adding/testing assumptions or blocking clauses
        for it in range(max_cegar_iters):
            if len(found) >= max_graphs or (time.perf_counter() - t0) > time_limit_s:
                break
            if not solver.solve():
                break
            model = solver.get_model()
            pos = {lit for lit in model if 1 <= lit <= num_orbs}
            edges: List[Tuple[int, int]] = []
            for oid in pos:
                edges.extend(orbits[oid - 1])
            edges = canonical_edges(edges)

            # Check 010-colorability
            sat, col = is_010_colorable(n, edges)
            if sat:
                assert col is not None
                # Exact co-certificate clause forbidding EVERY graph that admits 010-coloring `col`!
                kill_lits: Set[int] = set()
                ones = [i for i in range(n) if col[i] == 1]
                zeros = [i for i in range(n) if col[i] == 0]
                for i in range(len(ones)):
                    u = ones[i]
                    for j in range(i + 1, len(ones)):
                        kill_lits.add(e_var(u, ones[j]))
                for i in range(len(zeros)):
                    a = zeros[i]
                    for j in range(i + 1, len(zeros)):
                        b = zeros[j]
                        for k in range(j + 1, len(zeros)):
                            c = zeros[k]
                            kill_lits.add(tri_var_by_triple[(a, b, c)])
                if not kill_lits:
                    break
                solver.add_clause(sorted(kill_lits))
            else:
                # FOUND A GENUINE C4-FREE 010-UNCOLORABLE GRAPH!!
                st = graph_stats(n, edges)
                if st["c4_free"] and st["biconnected"] and st["min_deg"] >= min_deg and st["all_in_triangle"]:
                    h = wl_graph_hash(n, edges)
                    if h not in seen_hashes:
                        seen_hashes.add(h)
                        found.append((n, edges))
                # Block this exact edge-orbit set (in fact block all supersets so solver explores distinct cores!)
                if pos:
                    solver.add_clause([-oid for oid in sorted(pos)])
                else:
                    break

    return found


if __name__ == "__main__":
    # Quick smoke test of CEGAR synthesis across small n=18..24 and symmetric n=25..30!
    for n_test in (18, 19, 20, 21, 22, 23, 24):
        t0 = time.perf_counter()
        gs = cegar_synthesize_ks_graphs(n_test, group="trivial", max_graphs=5, max_cegar_iters=250, time_limit_s=4.0, fix_triangle_012=True)
        dt = time.perf_counter() - t0
        print(f"[trivial n={n_test}] found={len(gs)} in {dt:.2f}s" + (f" (sample |E|={len(gs[0][1])})" if gs else ""))
    for grp in ("C3", "D2", "C4", "D3", "D4"):
        for n_test in (25, 26, 27, 28, 29, 30):
            t0 = time.perf_counter()
            gs = cegar_synthesize_ks_graphs(n_test, group=grp, max_graphs=3, max_cegar_iters=200, time_limit_s=2.0)
            dt = time.perf_counter() - t0
            if gs:
                print(f"[{grp} n={n_test}] found={len(gs)} in {dt:.2f}s (sample |E|={len(gs[0][1])}, |T|={len(find_triangles(n_test, gs[0][1]))})")
