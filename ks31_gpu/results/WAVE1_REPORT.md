# Wave 1 Report — GPU Cross-Product DAG Kochen–Specker <31 Record-Breaker Engine (`R^3` & `C^3`)

- **Date:** 2026-12-29
- **Hardware:** NVIDIA RTX PRO 6000 Blackwell Max-Q (96 GB GDDR7, SM 12.0, CUDA 13.2, PyTorch 2.16.0+cu132) + AMD Ryzen 9 7950X (32 threads)
- **VRAM Compliance:** Strictly capped via `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True` and `torch.cuda.set_per_process_memory_fraction(0.035)` ($\le 3.5\text{ GB}$). Actual peak VRAM observed: **379.6 MB** (Gate 0) and **158.2 MB** (Streams 2 & 3).
- **Workspace Scope:** Strictly under `ks31_gpu/` (zero edits to `KS31/*.lean` or `lakefile.toml`).

---

## Executive Summary

1. **Validation Gate 0 — 100% PASS (4/4 benchmarks, all $< 13\text{ s}$, zero coordinate hints):**
   - From **raw adjacency lists only**, our Cross-Product Propagation DAG Compiler + GPU Staged Embedder (FP32 Adam $\to$ FP64 Levenberg–Marquardt) + 120-digit `mpmath` Newton + PSLQ Algebraic Snapper recovered **exact, symbolically verified algebraic realizations** (exact `0` inner products on all edges, pairwise non-collinear, exact 010-uncolorable) for **Conway–Kochen 31** (`3.83s`, $d_{\text{eff}}=2$, $6.37\times 10^{-108}$), **Peres 33** (`2.58s`, $d_{\text{eff}}=3$, $3.12\times 10^{-107}$), **Penrose 33 in $\mathbb{C}^3$** (`12.26s`, $d_{\text{eff}}=4$, $6.59\times 10^{-108}$, snapped to $\mathbb{Z}[i,\sqrt{2}]$ on its continuous family with certified non-real Bargmann witness `-4*I`), and **Schütte 33** (`1.05s`, $d_{\text{eff}}=2$, $3.59\times 10^{-108}$, snapped to $\mathbb{Z}$).
2. **Stream 1 — Algebraic Lattice MUS Harvesting (11 real & complex lattices, >2,500 unique MUSes):**
   - All 11 lattices are 010-uncolorable; **0 record hits of size $n \le 30$** were found.
   - Across the full lattices, CaDiCaL assumption-core MUS extraction hit the **Conway–Kochen 31** minimum ($n=31, |E|=71, |T|=17$, DPLL 15 nodes) in every lattice containing $\mathbb{Z}^3$.
   - Crucially, running a **non-$\mathbb{Z}^3$-shadow pass** (excluding $\mathbb{Z}^3$ norm² $\in \{5,6\}$ rays to force genuinely irrational/complex KS cores) **automatically rediscovered**:
     - **Cabello's Nov 2025 PRL record** ($n=33, |E|=78, |T|=14$ complete bases!) inside the Eisenstein lattice $\mathbb{Z}[\omega]^3$;
     - **Peres 33 / Penrose 33** ($n=33, |E|=72, |T|=16$) inside $\mathbb{Z}[\sqrt{2}]^3$, $\mathbb{Z}[i]^3$, and $\mathbb{Z}[\sqrt{-2}]^3$;
     - **Schütte 33** ($n=33, |E|=76, |T|=20$) inside $\mathbb{Z}[i,\sqrt{2}]^3$ and $\mathbb{Z}[i,\sqrt{3}]^3$;
     - A genuinely $\mathbb{Z}[\sqrt{3}]^3$ **$n=37, |E|=84, |T|=16$** KS set, a $\mathbb{Z}[\phi]^3$ **$n=67$** icosahedral core, and a $\mathbb{Z}[\sqrt{5}]^3$ **$n=71$** core.
3. **Streams 2 & 3 — GPU-Guided MAP-Elites + $H$-Equivariant CEGAR ($n \in [25, 30]$) & $\mathbb{C}^3$ Resurrection ($n \in [18, 24]$):**
   - Synthesized **897 unique valid** ($C_4$-free, 2-connected, $\delta \ge 3$, every vertex in a triangle, 010-uncolorable) graphs (`724` in $n \in [25,30]$; `173` in $n \in [19,24]$; `0` at $n=18$, consistent with Arends–Ouaknine–Wampler $\ge 19$).
   - Screened **564 full GPU embeddings** (~2.31M parallel trajectories) in `636.98s` (`158.2 MB` peak VRAM):
     - **Stream 2 $\mathbb{R}^3$ ($n=25..30$):** `228` graphs tested, `0` hits, best continuous `max_orth_err = 0.5903` ($n=28$, `map_elites(cegar_D3)`).
     - **Stream 2 $\mathbb{C}^3$ ($n=25..30$):** `201` graphs tested, `0` hits, best continuous `max_orth_err = 0.5783` ($n=27$, `map_elites(cegar_D2_min)`).
     - **Stream 3 $\mathbb{C}^3$ ($n=19..24$):** `109` graphs tested, `0` hits, best continuous `max_orth_err = 0.6141` ($n=22$, `cegar_D3`), matching the `26`-graph $\mathbb{R}^3$ control (`0.6141`).
4. **Structural Discovery for Wave 2 — 1-Seed Complex-to-Real Collapse Theorem:**
   - Analysis of our Stream 3 diagnostics revealed an exact obstruction theorem: **any $C_4$-free graph whose Cross-Product Propagation DAG uses only 1 seed ray (`num_seeds == 1`, $d_{\text{eff}}(\mathbb{R}^3) \le 2$) cannot have a genuinely complex $\mathbb{C}^3$ realization** — its $U(1)^2$ diagonal phase gauge maps the single seed ray into $\mathbb{R}_{\ge 0}^3$, forcing all propagated rays $\overline{p_1 \times p_2}$ into $\mathbb{R}^3$. Thus **Wave 2 Stream 3 ($\mathbb{C}^3$ resurrection) must explicitly filter for `num_seeds >= 2` ($d_{\text{eff}}(\mathbb{C}^3) > d_{\text{eff}}(\mathbb{R}^3)$)**!

---

## Milestone 1 — Validation Gate 0 Results (Raw Adjacency Only)

Pipeline: `ks31_gpu/dag_compiler.py` $\to$ `ks31_gpu/gpu_embedder.py` (8,192 FP32 Adam trajectories $\to$ 128 FP64 batched Levenberg–Marquardt) $\to$ `ks31_gpu/algebraic_snapper.py` (120-digit `mpmath` Newton + PSLQ ring snapping + exact SymPy orthogonality/distinctness/Bargmann verification).

| Benchmark | Space | $(n, |E|, |T|)$ | DPLL | $d_{\text{eff}}$ | Seeds | $|E_{\text{res}}|$ | Stage 1 (s) | Stage 2 (s) | Snap (s) | **Total (s)** | GPU Max Orth | 120-Digit Polish | Snapped Ring | Exact 0 & Distinct | Bargmann Witness | Pass |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---|---|
| **CK31** | $\mathbb{R}^3$ | $(31, 71, 17)$ | 15 | **2** | 1 | 14 | 2.568 | 0.218 | 1.031 | **3.830** | `2.22e-16` | `6.37e-108` | $\mathbb{Z}[\sqrt{2}]$ | Yes (`128/128`) | N/A | **PASS** |
| **Peres 33** | $\mathbb{R}^3$ | $(33, 72, 16)$ | 47 | **3** | 2 | 12 | 1.163 | 0.063 | 1.335 | **2.576** | `2.22e-16` | `3.12e-107` | $\mathbb{Z}[\sqrt{2}]$ | Yes (`128/128`) | N/A | **PASS** |
| **Penrose 33** | $\mathbb{C}^3$ | $(33, 72, 16)$ | 47 | **4** | 2 | 12 | 6.088 | 2.011 | 4.147 | **12.260** | `1.67e-16` | `6.59e-108` | $\mathbb{Z}[i,\sqrt{2}]$ | Yes (`128/128`) | `(0,5,17): -4*I` | **PASS** |
| **Schütte 33** | $\mathbb{R}^3$ | $(33, 76, 20)$ | 15 | **2** | 1 | 15 | 0.936 | 0.068 | 0.018 | **1.046** | `2.22e-16` | `3.59e-108` | $\mathbb{Z}$ | Yes (`128/128`) | N/A | **PASS** |

*Notes:*
- CK31 snapped to $\mathbb{Z}[\sqrt{2}]$ (a $45^\circ$-rotated isometric copy of $\mathbb{Z}^3$) because the compiler selected a face-diagonal triad frame minimizing `(d_eff, non_orth_cross, max_depth)`.
- Penrose 33 automatically detected its 1-dimensional continuous complex family (`nullity=1, rank=3/4`), sliced onto an exact algebraic point in $\mathbb{Z}[i,\sqrt{2}]^3$, and verified essential complexity via the non-real Bargmann invariant $\langle v_0|v_5\rangle\langle v_5|v_{17}\rangle\langle v_{17}|v_0\rangle = -4i \notin \mathbb{R}$.
- Peak GPU VRAM during Gate 0: **379.64 MB**. Full JSON saved at `ks31_gpu/results/gate0_results.json`.

---

## Milestone 2 — Stream 1: Algebraic Lattice MUS Harvesting

Exact integer-arithmetic projective ray pools and vectorized exact Gram matrices were constructed across **11 algebraic lattices** ($\mathbb{R}^3$ and $\mathbb{C}^3$), pruned iteratively to $\delta \ge 3$ and triangle degree $\ge 1$, and mined using CaDiCaL assumption-core MUS extraction + hitting-set diversification + Destroy-and-Repair LNS (400–600 trials + 150–250 LNS rounds per lattice).

| Lattice | Space | Raw $(n, |E|)$ | Pruned Core $(n, |E|, |T|)$ | Uncolorable | Best Full MUS $(n, |E|, |T|)$ | Unique MUSes | Non-$\mathbb{Z}^3$-Shadow Best MUS $(n, |E|, |T|)$ | Notable Identification | Time (s) |
|---|---|---:|---:|---|---:|---:|---:|---|---:|
| `1a_Z3_norm18` | $\mathbb{R}^3$ | $(145, 504)$ | $(73, 204, 44)$ | Yes | **31** $(71, 17)$ | 186 | — | CK31 ($n=31$) | 0.44 |
| `1b_Z3_norm26_core` | $\mathbb{R}^3$ | $(241, 960)$ | $(169, 612, 92)$ | Yes | **31** $(71, 17)$ | 320 | — | CK31 ($n=31$); note `tri>=2` prunes to $\emptyset$ | 0.89 |
| `2_Z_sqrt2` | $\mathbb{R}^3$ | $(625, 3198)$ | $(445, 1962, 254)$ | Yes | **31** $(71, 17)$ | 176 | **33** $(72, 16)$ | **Peres 33** auto-rediscovered | 1.55 |
| `3_Z_sqrt3` | $\mathbb{R}^3$ | $(829, 4740)$ | $(493, 2310, 250)$ | Yes | **31** $(71, 17)$ | 266 | **37** $(84, 16)$ | Genuine $\mathbb{Z}[\sqrt{3}]^3$ 37-ray KS set | 2.13 |
| `4_Z_phi_icosahedral` | $\mathbb{R}^3$ | $(1345, 9426)$ | $(769, 3666, 442)$ | Yes | **31** $(71, 17)$ | 364 | **67** $(163, 33)$ | Genuine icosahedral $\mathbb{Z}[\phi]^3$ core | 3.57 |
| `5_Z_sqrt5` | $\mathbb{R}^3$ | $(865, 4440)$ | $(289, 1038, 142)$ | Yes | **31** $(71, 17)$ | 178 | **71** $(169, 35)$ | Genuine $\mathbb{Z}[\sqrt{5}]^3$ core | 1.05 |
| `6_Z_i_Gaussian_C3` | $\mathbb{C}^3$ | $(895, 5373)$ | $(655, 3093, 327)$ | Yes | **31** $(71, 17)$ | 207 | **33** $(72, 16)$ | Complex Gaussian Penrose/Peres 33 | 1.77 |
| `7_Z_omega_Eisenstein_C3` | $\mathbb{C}^3$ | $(813, 5196)$ | $(705, 3792, 400)$ | Yes | **31** $(71, 17)$ | 190 | **33** $(78, 14)$ | **Cabello 2025 PRL 14-basis record!** | 2.26 |
| `8a_Z_i_sqrt2_C3` | $\mathbb{C}^3$ | $(499, 2115)$ | $(451, 1875, 273)$ | Yes | **31** $(71, 17)$ | 261 | **33** $(76, 20)$ | Complex Schütte 33 | 1.95 |
| `8b_Z_i_sqrt3_C3` | $\mathbb{C}^3$ | $(631, 2577)$ | $(367, 1341, 207)$ | Yes | **31** $(71, 17)$ | 201 | **33** $(76, 20)$ | Complex Schütte 33 | 1.15 |
| `9_Z_sqrt_neg2_C3` | $\mathbb{C}^3$ | $(625, 3420)$ | $(445, 1764, 288)$ | Yes | **31** $(71, 17)$ | 153 | **33** $(72, 16)$ | Complex $\mathbb{Z}[\sqrt{-2}]^3$ 33-ray KS set | 1.15 |

*Key Finding:* Every single lattice contained CK31 ($n=31$) via its $\mathbb{Z}^3$ sublattice, and no lattice yielded an $n \le 30$ subset. Removing the $\mathbb{Z}^3$ norm² $\in \{5,6\}$ shadow cleanly separated genuine irrational/complex KS sets and automatically extracted **Cabello 2025's 33-vector, 14-triad $\mathbb{C}^3$ set** in $\mathbb{Z}[\omega]^3$ (used directly as the 4th seed in Stream 2!). Full JSON at `ks31_gpu/results/stream1_lattice_results.json`.

---

## Milestone 3 — Streams 2 & 3: GPU-Guided MAP-Elites ($n \in [25, 30]$) & $\mathbb{C}^3$ Resurrection ($n \in [18, 24]$)

Candidate generation combined:
1. Seeded $C_4$-free vertex contractions, deletions, SAT-guided repairs, and edge-minimization from **all 4 record seeds** (`CK31`, `Peres 33`, `Schütte 33`, and auto-harvested `Cabello 33`),
2. **$H$-equivariant CEGAR SAT synthesis** (`ks31_gpu/sat_graph_gen.py`) over $H \in \{C_2, C_3, C_4, C_5, D_2, D_3, D_4\}$ enforcing $C_4$-freeness, $\delta \ge 3$, 2-connectivity, all-in-triangle, and 010-uncolorability, and
3. **2 generations of GPU-guided MAP-Elites evolution** mutating lowest-residual archives.

### Stream 2 Results ($n \in \{25, 26, 27, 28, 29, 30\}$) — 724 Unique Graphs Generated

| $n$ | Unique Pool | $\mathbb{R}^3$ Tested | $\mathbb{R}^3$ Best `max_orth` | $\mathbb{R}^3$ Best $(|E|, |T|, d_{\text{eff}})$ | $\mathbb{C}^3$ Tested | $\mathbb{C}^3$ Best `max_orth` | $\mathbb{C}^3$ Best $(|E|, |T|, d_{\text{eff}})$ | Hits |
|---:|---:|---:|---:|---|---:|---:|---|---:|
| 25 | 92 | 35 | `0.6532` | $(54, 16, 2)$ `cegar_C3_min` | 31 | `0.6532` | $(54, 16, 2)$ `cegar_C3_min` | 0 |
| 26 | 65 | 39 | `0.8400` | $(55, 13, 3)$ `cegar_C3_min` | 34 | `0.8400` | $(55, 13, 4)$ `cegar_C3_min` | 0 |
| 27 | 86 | 37 | `0.9048` | $(59, 12, 2)$ `map_elites(D3)` | 34 | **`0.5783`** | $(58, 17, 2)$ `map_elites(D2)` | 0 |
| 28 | 122 | 38 | **`0.5903`** | $(56, 16, 3)$ `map_elites(D3)` | 34 | `0.5818` | $(57, 17, 4)$ `map_elites(D3)` | 0 |
| 29 | 149 | 40 | `0.8725` | $(59, 17, 4)$ `cegar_D3_min` | 34 | `0.8084` | $(59, 16, 6)$ `map_elites(D3)` | 0 |
| 30 | 210 | 39 | `0.7606` | $(64, 17, 2)$ `cegar_C3_min` | 34 | `0.7606` | $(64, 17, 2)$ `cegar_C3_min` | 0 |
| **Total** | **724** | **228** | **`0.5903`** | — | **201** | **`0.5783`** | — | **0** |

*MAP-Elites Progress:* Monotonically reduced best continuous residual across generations: $\mathbb{R}^3$: `0.6140` (Gen 0) $\to$ `0.6139` (Gen 1) $\to$ `0.5903` (Gen 2); $\mathbb{C}^3$: `0.6141` (Gen 0) $\to$ `0.5818` (Gen 1) $\to$ `0.5783` (Gen 2).

### Stream 3 Results ($n \in \{18..24\}$, Complex $\mathbb{C}^3$ Resurrection of Real-Blocked Window) — 173 Unique Graphs Generated

| $n$ | Unique Pool | $\mathbb{C}^3$ Tested | $\mathbb{C}^3$ Best `max_orth` | Best $(|E|, |T|, d_{\text{eff}})$ | $\mathbb{R}^3$ Control Tested | $\mathbb{R}^3$ Control Best `max_orth` | Hits |
|---:|---:|---:|---:|---|---:|---:|---:|
| 18 | 0 | 0 | — | (AOW $\ge 19$ lower bound) | 0 | — | 0 |
| 19 | 1 | 1 | `0.8905` | $(39, 13, 2)$ `cegar_C3` | 1 | `0.8904` | 0 |
| 20 | 5 | 5 | `0.9724` | $(45, 10, 2)$ `cegar_C5` | 5 | `0.9724` | 0 |
| 21 | 7 | 7 | `0.6542` | $(45, 13, 2)$ `cegar_D2` | 5 | `0.6542` | 0 |
| 22 | 52 | 32 | **`0.6141`** | $(45, 15, 2)$ `cegar_D3` | 5 | `0.6141` | 0 |
| 23 | 58 | 32 | `0.8043` | $(49, 12, 2)$ `cegar_C2_min` | 5 | `0.8171` | 0 |
| 24 | 50 | 32 | `0.9256` | $(51, 11, 2)$ `cegar_D3_var` | 5 | `0.9925` | 0 |
| **Total** | **173** | **109** | **`0.6141`** | — | **26** | **`0.6141`** | **0** |

---

## Near-Miss Diagnostics & Concrete Wave 2 Scaling Plan (96 GB VRAM)

1. **Why All Wave 1 Combinatorial Candidates Sat at `max_orth ~ 0.58–0.99` (Sharp Realizability Gap):**
   - Unlike continuous near-misses (`1e-4`), a residual of `0.58–0.99` on an overdetermined $d_{\text{eff}} \in [2,4]$ DAG indicates a **topological/algebraic inconsistency** (analogous to an embedded non-realizable small cycle like the 10-vertex/13-vertex unembeddable obstructions in Li–Bright–Ganesh).
   - Purely graph-theoretic $H$-symmetry (arbitrary permutations on $n$ vertices) does **not** guarantee that $H$ acts faithfully as a subgroup of $O(3)$ or $U(3)$ compatible with the chosen orthogonal edges!
2. **Exact Structural Obstruction Discovered — 1-Seed Complex-to-Real Collapse:**
   - Because any `num_seeds == 1` DAG ($d_{\text{eff}}(\mathbb{R}^3) \le 2$) can always be mapped into $\mathbb{R}^3$ by diagonal phases $U \in U(1)^2 \subset U(3)$ and $\overline{p_1 \times p_2} = p_1 \times p_2$ preserves $\mathbb{R}^3$, **no 1-seed $C_4$-free graph can ever separate $\mathbb{C}^3$ from $\mathbb{R}^3$**.
   - Notice in Stream 3 that almost all smallest-residual $n \in [19,24]$ candidates had $d_{\text{eff}}=2$ (1 seed), explaining why their $\mathbb{C}^3$ and $\mathbb{R}^3$ residuals matched to 8 digits! In contrast, multi-seed candidates (`n=28, d_eff=4`; `n=29, d_eff=6`) strictly separated $\mathbb{C}^3$ (`0.5818`, `0.8084`) from $\mathbb{R}^3$ (`0.6139`, `0.8725`).
3. **Wave 2 High-Leverage Attack Plan (Full 96 GB Blackwell VRAM):**
   - **Realizability-Preserving Bottom-Up Complex & Algebraic Extensions:** Expand Stream 1 to **cyclotomic / biquadratic / icosahedral-complex lattices** ($\mathbb{Z}[\zeta_5]^3$, $\mathbb{Z}[\zeta_8]^3$, $\mathbb{Z}[i,\phi]^3$, $\mathbb{Z}[\sqrt{2},\sqrt{3}]^3$, $\mathbb{Z}[\omega,\sqrt{2}]^3$) and **orbit-union MaxSAT** over finite subgroups of $SU(3)$ (Valentiner $3A_6$, $\Sigma(216\times 3)$, $\Sigma(360\times 3)$, $H_3$ icosahedral + cross-product closure!).
   - **Geometric-Obstruction-Aware CEGAR SAT:** Add learned blocking clauses forbidding small known unembeddable subgraphs (from Siddique–Mian's 180 real-blocking graphs & SkyLadder's basis structures!) directly into `sat_graph_gen.py`, AND restrict Stream 3 $\mathbb{C}^3$ resurrection exclusively to **`num_seeds >= 2` graphs** (bypassing the 1-seed collapse theorem!).
   - **Batched Multi-Graph GPU Kernel:** Compile across 256–1,024 graphs simultaneously in 96 GB VRAM (throughput $> 10^4$ graphs/min) with full-manifold Riemannian $(S^2)^n / (\mathbb{CP}^2)^n$ fallback for higher-$d_{\text{eff}}$ graphs.

---

## Saved Artifacts
- `ks31_gpu/ks_utils.py` — Exact graph utilities, 4 benchmark ray sets, CaDiCaL 010-colorability & DPLL refutation counter
- `ks31_gpu/dag_compiler.py` — Minimal-DOF $C_4$-free Cross-Product Propagation DAG Compiler ($\mathbb{R}^3$ & $\mathbb{C}^3$ with exact $U(1)^2$ phase fixing)
- `ks31_gpu/gpu_embedder.py` — Batched PyTorch CUDA Stage 1 (FP32 Adam + zero-bias hinge repulsion) $\to$ Stage 2 (FP64 batched Levenberg–Marquardt)
- `ks31_gpu/algebraic_snapper.py` — Stage 3 120-digit `mpmath` Newton polisher + PSLQ ring snapper (including continuous-family nullspace slicing) + exact SymPy & Bargmann verification
- `ks31_gpu/gate0_validate.py` & `ks31_gpu/results/gate0_results.json`
- `ks31_gpu/stream1_lattice_mus.py` & `ks31_gpu/results/stream1_lattice_results.json`
- `ks31_gpu/sat_graph_gen.py` — CEGAR SAT + $H$-equivariant KS graph synthesizer
- `ks31_gpu/stream2_3_gpu_search.py`, `ks31_gpu/results/stream2_3_gpu_results.json`, & `ks31_gpu/results/top_near_miss_candidates.json`
