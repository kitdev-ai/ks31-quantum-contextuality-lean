# `ks31-quantum-contextuality-lean`

**Machine-Checked 3D Kochen–Specker Contextuality, the 1-Seed Complex-to-Real Collapse Theorem, GPU Cross-Product DAG Search, and an Exact Rational $d = 12$ Lean 4 Certificate for $I_{3322}$.**

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-green.svg)](LICENSE)
[![Paper/Reports License: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Reports-CC--BY--4.0-lightgrey.svg)](LICENSE-CC-BY-4.0)

> **Companion Paper (6-page two-column PDF + arXiv LaTeX bundle, tag `v0.1.0`):** [`paper/ks31_i3322_paper.pdf`](paper/ks31_i3322_paper.pdf) | [`paper/main.tex`](paper/main.tex) | [`paper/arxiv_source.tar.gz`](paper/arxiv_source.tar.gz)

---

## Four Verified Pillars

### 1. The 1-Seed Complex-to-Real Collapse Theorem (`KS31/ComplexCollapse.lean`)
A machine-checked structural obstruction theorem for complex $\mathbb{C}^3$ Kochen–Specker realizations:
- **`one_seed_complex_dag_realizable_in_R3`**: If an orthogonality graph $G$ admits a cross-product propagation DAG built from one orthogonal frame triad $\{t_0, t_1, t_2\}$ and at most one free seed ray (`OneSeedDAG G`), then *every* faithful Hermitian-orthogonal realization of $G$ in $\mathbb{C}^3$ yields (via explicit unitary frame alignment $W \in U(3)$ and diagonal phase gauge $U \in U(1)^3$ constructed in the proof) a purely real faithful realization in $\mathbb{R}^3$.
- **`complex_escaping_R3_requires_two_seeds`**: Any $\mathbb{C}^3$-realizable orthogonality graph escaping real $\mathbb{R}^3$ non-embeddability obstructions — such as Li & Ganesh's November 2026 *SkyLadder* certified $\ge 25$ lower bound (`arXiv:2611.35799`) — satisfies `IsEmpty (OneSeedDAG G)` and **necessarily requires $\ge 2$ independent seed rays** beyond the frame triad.

### 2. Zero-`sorry`, Zero-`native_decide` Lean 4.36.0 KS Verifier (`KS31/AlgebraicRings.lean`, `KS31/KS31Verifier.lean`, `KS31/Benchmarks.lean`)
Computable exact algebraic rings (`QuadInt d`, `BiquadInt d₁ d₂`, `ComplexQuadInt d`) with proved-injective homomorphisms into $\mathbb{R}$ and $\mathbb{C}$, paired with a sound unit-propagating DPLL refutation checker (`verifyRefutation_sound`) verified inside Lean's kernel via `decide`:
- **Conway–Kochen 31** (`ck31_isKSSetReal`): 31 rays, 71 edges, 17 triads in $\mathbb{Z}^3 \hookrightarrow \mathbb{R}^3$ (15 decision/conflict nodes; 184 total refutation steps).
- **Peres 33** (`peres33_isKSSetReal`): 33 rays, 72 edges, 16 triads in $\mathbb{Z}[\sqrt{2}]^3 \hookrightarrow \mathbb{R}^3$ (47 decision/conflict nodes; 471 total refutation steps).
- **Penrose 33** (`penrose33_isKSSetComplex` + `penrose33_bargmann_im_ne_zero`): 33 complex rays in $\mathbb{Z}[i, \sqrt{2}]^3 \hookrightarrow \mathbb{C}^3$ together with a formal proof (`bargmann3_im_eq_zero_of_real_unitary`) that its non-real Bargmann invariant $\Delta_3(v_0, v_5, v_{17}) = 1 - i\sqrt{2}$ ($\operatorname{Im} = -\sqrt{2} \neq 0$) witnesses unitary inequivalence to any real ray set in $\mathbb{R}^3$.

### 3. GPU Cross-Product Propagation DAG Engine & Wave 1 Search (`ks31_gpu/`)
- **Validation Gate 0 (4/4 PASS from raw adjacency only, $< 13\text{ s}$ each, peak 379.64 MB VRAM):**
  - **CK31** ($\mathbb{R}^3$): $62 \to 2$ DOF, recovered in **3.83s** to 120-digit residual `6.37e-108` ($\mathbb{Z}[\sqrt{2}]$ rotated copy of $\mathbb{Z}^3$).
  - **Peres 33** ($\mathbb{R}^3$): $66 \to 3$ DOF, recovered in **2.58s** to `3.12e-107` ($\mathbb{Z}[\sqrt{2}]$).
  - **Penrose 33** ($\mathbb{C}^3$): $66 \to 4$ DOF, recovered in **12.26s** to `6.59e-108` ($\mathbb{Z}[i, \sqrt{2}]$, continuous 1D family sliced automatically, certified Bargmann witness `(0, 5, 17): -4*I`; differs in unnormalized slice/scaling from the canonical Gould–Aravind witness `1 - i\sqrt{2}` in `KS31/Benchmarks.lean`, both strictly non-real).
  - **Schütte 33** ($\mathbb{R}^3$, Bub 1996): $66 \to 2$ DOF, recovered in **1.05s** to `3.59e-108` ($\mathbb{Z}$).
- **Stream 1 — 11-Lattice Algebraic MUS Harvest (`ks31_gpu/results/stream1_lattice_results.json`):** Harvested **2,502 unique MUSes** across 11 real and complex lattices (0 hits $\le 30$). A non-$\mathbb{Z}^3$-shadow pass automatically rediscovered **Cabello's Nov 2025 *PRL* record** ($n=33, |E|=78, |T|=14$ complete bases in $\mathbb{Z}[\omega]^3$), Peres 33, Penrose 33, Schütte 33, plus genuine cores in $\mathbb{Z}[\sqrt{3}]^3$ ($37$v), $\mathbb{Z}[\phi]^3$ ($67$v), and $\mathbb{Z}[\sqrt{5}]^3$ ($71$v).
- **Streams 2 & 3 — CEGAR SAT + GPU MAP-Elites (`ks31_gpu/results/stream2_3_gpu_results.json`):** Synthesized 897 unique valid graphs (`724` in $n \in [25, 30]$, `173` in $n \in [19, 24]$, `0` at $n = 18$) and screened **564 full GPU embeddings** ($564 \times 4,096 \approx 2.31\text{M}$ parallel trajectories) in `636.98s` (`158.2 MB` peak VRAM), finding 0 hits (unpaired Stream 2 pool minima: `max_orth = 0.5903` in $\mathbb{R}^3$ at $n=28$ and `0.5783` in $\mathbb{C}^3$ on a distinct 1-seed $d_{\mathrm{eff}}=2$ graph at $n=27$; Stream 3: `0.6141` at $n=22$ matching the paired $\mathbb{R}^3$ control). Full details in [`ks31_gpu/results/WAVE1_REPORT.md`](ks31_gpu/results/WAVE1_REPORT.md).

### 4. $I_{3322}$ Local-Dimension Sweep ($d = 2..12$) & Independent Lean 4 $d = 12$ Certificate (`i3322_hunt/`, `KS31/I3322Cert.lean`)
Building on Jef Pauwels' Lean-certified finite-dimensional non-attainment theorem (`arXiv:2608.29734`, `jefpauwels/i3322-lean`) and Maurizio Falconi's December 2026 paper (`arXiv:2612.40716`, which proved $\beta_2 = \beta_3 = \beta_4 = 1/4$, certified an exact open-chain bound $\le 1/4 - 10^{-4}$ for $d \le 11$, and constructed an explicit rational $d = 12$ Pál–Vértesi chain witness $> 1/4 + 6 \times 10^{-5}$):
- **Independent zero-trust Lean 4.36.0 rational certificate (`KS31/I3322Cert.lean`):** Explicit rational tangent-snapped projectors over $\mathbb{R}^{12} \otimes \mathbb{R}^{12}$ (exact rational value `0.250063554665`, `stateNormSq = 1,000,810`) proving inside Lean's kernel:
  - `i3322_d2_attains_quarter`: exact $d = 2$ strategy attaining $1/4$;
  - `i3322_d12_gt_sharp`: $\beta_{12}(I_{3322}) > 1/4 + 635/10^7 = 0.2500635$;
  - `i3322_d12_gt_quarter`: $\beta_{12}(I_{3322}) > 1/4$.
- **Unconstrained (non-chain) GPU seesaw sweeps + fixed-rank Grassmannian L-BFGS explorations across $d = 2..12$ (`i3322_hunt/i3322_sweep_results.json`):** All unconstrained real seesaw (256–1,024 restarts), complex seesaw (128–512 restarts), and fixed-rank L-BFGS escapes ($d=5..11$) remained at `0.250000000000` (within FP64 roundoff $\le 4.4 \times 10^{-15}$), while the 1D brickwork chain climbed monotonically to `0.249855` at $d=11$ (consistent with Falconi's $\le 1/4 - 10^{-4}$ open-chain bound) and crossed sharply at $d=12$ (`0.250064365191`).
  - *Narrow-basin caveat:* Even at $d = 12$ (where a real violation $> 1/4$ exists), unconstrained real seesaw hit `0/256` and complex seesaw hit `1/128` (`0.78%`), so `0/256` real / `0/128` complex hits at $d = 11$ provide empirical evidence rather than a proof against narrow-basin non-chain strategies in $d \in [5, 11]$.

---

## Lean 4.36.0 Axiom & Build Audit

Verified cleanly with `lake build KS31` (**6,384 jobs, 0 errors, 0 `sorry`, 0 custom axioms, 0 `native_decide`**). Every flagship theorem depends exclusively on Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Theorem (`KS31.*`) | Module | Certified Statement | Axioms |
|---|---|---|---|
| `ck31_isKSSetReal` | `KS31/Benchmarks.lean` | Conway–Kochen 31 in $\mathbb{Z}^3 \hookrightarrow \mathbb{R}^3$ | `[propext, Classical.choice, Quot.sound]` |
| `peres33_isKSSetReal` | `KS31/Benchmarks.lean` | Peres 33 in $\mathbb{Z}[\sqrt{2}]^3 \hookrightarrow \mathbb{R}^3$ | `[propext, Classical.choice, Quot.sound]` |
| `penrose33_isKSSetComplex` | `KS31/Benchmarks.lean` | Penrose 33 in $\mathbb{Z}[i,\sqrt{2}]^3 \hookrightarrow \mathbb{C}^3$ | `[propext, Classical.choice, Quot.sound]` |
| `penrose33_bargmann_im_ne_zero` | `KS31/Benchmarks.lean` | Triple `(0,5,17)`: $\operatorname{Im}\Delta_3 = -\sqrt{2} \neq 0$ | `[propext, Classical.choice, Quot.sound]` |
| `one_seed_complex_dag_realizable_in_R3` | `KS31/ComplexCollapse.lean` | 1-seed $\mathbb{C}^3$ DAG $\implies \mathbb{R}^3$ realization | `[propext, Classical.choice, Quot.sound]` |
| `complex_escaping_R3_requires_two_seeds` | `KS31/ComplexCollapse.lean` | $\mathbb{C}^3 \setminus \mathbb{R}^3 \implies \texttt{IsEmpty (OneSeedDAG G)}$ | `[propext, Classical.choice, Quot.sound]` |
| `i3322_d2_attains_quarter` | `KS31/I3322Cert.lean` | Exact $d=2$ strategy attaining $I_{3322} = 1/4$ | `[propext, Classical.choice, Quot.sound]` |
| `i3322_d12_gt_sharp` | `KS31/I3322Cert.lean` | Exact $d=12$ strategy achieving $I_{3322} > 0.2500635$ | `[propext, Classical.choice, Quot.sound]` |
| `i3322_d12_gt_quarter` | `KS31/I3322Cert.lean` | Corollary: $\beta_{12}(I_{3322}) > 1/4$ | `[propext, Classical.choice, Quot.sound]` |

---

## Quick Start & Reproducibility

### 1. Verify Lean 4 Proofs (CPU only)
```bash
git clone https://github.com/kitdev-ai/ks31-quantum-contextuality-lean.git
cd ks31-quantum-contextuality-lean
lake exe cache get   # fetch prebuilt Mathlib oleans for Lean v4.36.0
lake build KS31
```

### 2. Install Python Dependencies
```bash
pip install -r requirements.txt
# Plus PyTorch (CPU or CUDA) from https://pytorch.org/get-started/locally/
```
Note: GPU scripts compute a safe device-aware CUDA VRAM cap automatically (giving consumer 8–12 GB GPUs $\ge 2.5\text{ GB}$ while keeping 96 GB workstations gently capped); override via `KS31_VRAM_FRACTION=<0..1>` (`0` disables capping).

### 3. Reproduce Gate 0 KS Recovery & Wave 1 Search
```bash
python3 -m ks31_gpu.gate0_validate
python3 -m ks31_gpu.stream1_lattice_mus
python3 -m ks31_gpu.stream2_3_gpu_search
```

### 4. Reproduce $I_{3322}$ Dimension Sweep ($d = 2..12$)
```bash
python3 i3322_hunt/hunt_i3322_dim.py
```
This reproduces the $d = 2..12$ sweep and compact rational snap (`0.25005619`, denominators $\le (30, 120)$); `KS31/I3322Cert.lean` formally certifies the sharper rational witness (`0.250063554665`, denominators up to `(52, 237)` and $s_{\max} = 400$).

### 5. Regenerate Figures & Companion Paper
```bash
python3 paper/generate_figures.py
typst compile paper/main.typ paper/ks31_i3322_paper.pdf
```

---

## Repository Layout

```text
├── KS31.lean                           # Root Lean library importing all 5 modules
├── KS31/
│   ├── AlgebraicRings.lean             # QuadInt, BiquadInt, ComplexQuadInt + injectivity
│   ├── KS31Verifier.lean               # Sound DPLL RefutationTree + real/complex bridges
│   ├── Benchmarks.lean                 # CK31, Peres 33, Penrose 33 + Bargmann witness
│   ├── ComplexCollapse.lean            # 1-Seed Complex-to-Real Collapse Theorem
│   └── I3322Cert.lean                  # Exact d=2 (=1/4) and d=12 (>0.2500635) Lean 4 certs
├── ks31_gpu/                           # GPU Cross-Product DAG compiler, LM, PSLQ snapper, Wave 1 data
│   └── results/WAVE1_REPORT.md         # Full Wave 1 experimental report + JSON artifacts
├── i3322_hunt/                         # d=2..12 GPU seesaw, brickwork chain, rational snapper
│   ├── hunt_i3322_dim.py
│   └── i3322_sweep_results.json
├── paper/
│   ├── ks31_i3322_paper.pdf            # Visually verified 6-page two-column paper PDF
│   ├── main.typ                        # Typst source
│   ├── main.tex, main.bbl & references.bib  # arXiv-ready LaTeX + verified BibTeX/bbl
│   ├── arxiv_source.tar.gz             # Packaged arXiv LaTeX + main.bbl + vector PDF figures
│   ├── generate_figures.py             # Reproducible matplotlib vector figure generator
│   └── figures/                        # Vector PDF & SVG figures
├── requirements.txt                    # Python dependencies (including python-sat>=1.8.2)
├── CITATION.cff                        # Citation metadata
├── LICENSE                             # Apache-2.0 (root code license)
├── LICENSE-APACHE                      # Apache-2.0 (code)
└── LICENSE-CC-BY-4.0                   # CC-BY-4.0 (paper, figures, reports)
```

## License

- **Code** (`KS31/`, `ks31_gpu/`, `i3322_hunt/`, `paper/generate_figures.py`, build files): [Apache License 2.0](LICENSE) ([`LICENSE-APACHE`](LICENSE-APACHE)).
- **Paper, figures, and reports** (`paper/`, `README.md`, `ks31_gpu/results/WAVE1_REPORT.md`): [Creative Commons Attribution 4.0 International (CC-BY-4.0)](LICENSE-CC-BY-4.0).
