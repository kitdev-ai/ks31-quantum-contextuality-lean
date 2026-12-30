#set document(
  title: "Machine-Checked Contextuality and Nonlocality: The 1-Seed Complex-to-Real Collapse Theorem, GPU Cross-Product DAG Embedding for 3D Kochen–Specker Sets, and an Exact Rational d=12 Lean 4 Certificate for I3322",
  author: "Mohit (kitdev-ai)",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.58in, bottom: 0.58in, left: 0.55in, right: 0.55in),
  columns: 2,
  numbering: "1",
  number-align: center + bottom,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 7.4pt, fill: luma(100))
      #grid(
        columns: (1fr, auto),
        [_KS31 & $I_(3322)$: Machine-Checked Contextuality and Nonlocality_],
        [`kitdev-ai/ks31-quantum-contextuality-lean` (`v0.1.0`)]
      )
      #v(-6pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set columns(gutter: 0.24in)
#set text(font: "New Computer Modern", size: 8.4pt, lang: "en")
#set par(justify: true, leading: 0.51em, first-line-indent: 0pt)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  v(0.48em, weak: true)
  block(sticky: true)[
    #set text(size: 9.5pt, weight: "bold", fill: rgb("#1B365D"))
    #if it.numbering != none { counter(heading).display(); h(0.35em) }#it.body
  ]
  v(0.20em, weak: true)
}

#show heading.where(level: 2): it => {
  v(0.34em, weak: true)
  block(sticky: true)[
    #set text(size: 8.7pt, weight: "bold", fill: rgb("#2C3E50"))
    #if it.numbering != none { counter(heading).display(); h(0.3em) }#it.body
  ]
  v(0.20em, weak: true)
}

#show raw.where(block: false): box.with(
  fill: rgb("#F3F5F8"),
  inset: (x: 2.0pt, y: 0pt),
  outset: (y: 1.3pt),
  radius: 1.5pt,
)
#show raw: set text(font: "DejaVu Sans Mono", size: 6.95pt)

#let thmbox(title, body, accent: rgb("#1B365D"), bg: rgb("#F4F7FB")) = {
  v(0.28em)
  block(
    width: 100%,
    fill: bg,
    stroke: (left: 2.2pt + accent, rest: 0.4pt + luma(210)),
    inset: (x: 6.5pt, y: 4.8pt),
    radius: (right: 2.5pt),
    breakable: false,
  )[
    #text(weight: "bold", fill: accent)[#title.] #body
  ]
  v(0.24em)
}

// --- Full-width Title & Abstract Block ---
// Author note: surname, affiliation, and contact email may be added prior to arXiv upload.
#place(
  top + center,
  scope: "parent",
  float: true,
  [
    #align(center)[
      #text(size: 13.1pt, weight: "bold", fill: rgb("#1B365D"))[
        Machine-Checked Contextuality and Nonlocality: The 1-Seed Complex-to-Real Collapse Theorem, GPU Cross-Product DAG Embedding for 3D Kochen–Specker Sets, and an Exact Rational $d = 12$ Lean 4 Certificate for $I_(3322)$
      ]
      #v(0.38em)
      #text(size: 8.9pt, weight: "medium")[
        Mohit (kitdev-ai) #h(0.6em) $|$ #h(0.6em) #link("https://github.com/kitdev-ai/ks31-quantum-contextuality-lean")[`https://github.com/kitdev-ai/ks31-quantum-contextuality-lean`] (`v0.1.0`)
      ]
      #v(0.12em)
      #text(size: 7.75pt, fill: luma(90))[
        December 30, 2026 #h(0.8em) $|$ #h(0.8em) Formal Verification: Lean 4.36.0 / Mathlib (0 `sorry`, 0 custom axioms, 0 `native_decide`)
      ]
    ]
    #v(0.32em)
    #block(
      width: 100%,
      fill: rgb("#F7F9FC"),
      stroke: 0.5pt + rgb("#CBD5E1"),
      inset: (x: 9.5pt, y: 6.2pt),
      radius: 3pt,
    )[
      #set text(size: 8.0pt)
      #text(weight: "bold", fill: rgb("#1B365D"))[Abstract.]
      We present a unified Lean 4.36.0 verification framework and GPU-accelerated search engine targeting two central open problems in finite-dimensional quantum foundations: the minimum cardinality of three-dimensional Kochen–Specker (KS) sets and the local-dimension threshold for violating the $I_(3322)$ Bell inequality beyond the qubit ceiling $1/4$.
      First, we formalize a kernel-checked KS verifier (`KS31/KS31Verifier.lean`, `KS31/AlgebraicRings.lean`) certifying Conway–Kochen 31 in $ZZ^3 arrow.r.hook RR^3$, Peres 33 in $ZZ[sqrt(2)]^3 arrow.r.hook RR^3$, and Penrose 33 in $ZZ[i, sqrt(2)]^3 arrow.r.hook CC^3$ together with its non-real Bargmann invariant witness $Delta_3 = 1 - i sqrt(2)$, using zero `sorry`, zero custom axioms, and zero `native_decide`.
      Second, we prove the *1-Seed Complex-to-Real Collapse Theorem* (`KS31/ComplexCollapse.lean`): any orthogonality graph admitting a cross-product propagation DAG with at most one free seed ray beyond an orthogonal frame triad collapses under unitary gauge to a purely real $RR^3$ realization, proving that any genuinely complex $CC^3$ KS set escaping real non-embeddability obstructions (such as Li & Ganesh's November 2026 _SkyLadder_ $gt.eq 25$ lower bound) requires at least two independent seed rays.
      Third, our GPU cross-product DAG engine (`ks31_gpu/`) collapses Conway–Kochen 31 from $62 arrow 2$ degrees of freedom (recovering exact algebraic rays from raw adjacency in $3.83" s"$ to residual $6.37 times 10^(-108)$), mines $2,502$ unique minimal unsatisfiable subsets across 11 algebraic lattices (auto-rediscovering Cabello's 2025 _PRL_ 33-vector, 14-basis Eisenstein record in $ZZ[omega]^3$), and screens 564 candidate graphs across $n = 19 dots.c 30$.
      Fourth, complementing Pauwels' Lean-certified non-attainment theorem (`arXiv:2608.29734`) and Falconi's December 2026 exact results (`arXiv:2612.40716`, proving $beta_2 = beta_3 = beta_4 = 1/4$, an exact open-chain ceiling $lt.eq 1/4 - 10^(-4)$ for $d lt.eq 11$, and a rational $d = 12$ Pál–Vértesi chain witness $> 1/4 + 6 times 10^(-5)$), we provide (i) an independent zero-trust *Lean 4.36.0* kernel certification (`KS31/I3322Cert.lean`) of an exact rational $d = 12$ projective strategy over $RR^(12) times.o RR^(12)$ achieving $0.250063554665 > 1/4 + 635/10^7$, and (ii) unconstrained (non-chain) real and complex GPU seesaw sweeps plus fixed-rank Grassmannian L-BFGS explorations across $d = 2 dots.c 12$, explicitly documenting the narrow attraction basin at $d = 12$ (`0/256` real and `1/128` complex seesaw hits).
    ]
    #v(0.25em)
  ]
)

= Introduction

Two flagship quantitative problems in quantum foundations have reached sharp structural inflection points in late 2026:

1. *Minimum 3D Kochen–Specker (KS) Sets ($RR^3$ vs. $CC^3$):* Since Kochen and Specker's 117-ray construction [1], Peres's 33-ray system [2], and Conway and Kochen's 31-ray record [3], automated reasoning has steadily raised the lower bound in $RR^3$ from 18 [4] to 23/24 via SAT modulo symmetries [5] and SAT+CAS [6], and in November 2026 to a Lean-4-certified lower bound of 25 via the _SkyLadder_ basis-structure protocol [7]. Crucially, real non-embeddability certificates apply to $RR^3$; whether genuinely complex $CC^3$ realizations can resurrect 010-uncolorable graphs in $n in [19, 24]$ or beat 31 in $n in [25, 30]$ remains open. Meanwhile, Cabello broke the minimum-basis record in $CC^3$ with a 33-ray, 14-triad configuration [8].

2. *Local-Dimension Threshold for $I_(3322)$:* The Collins–Gisin $I_(3322)$ inequality [9] is the simplest bipartite Bell inequality beyond CHSH. Pál and Vértesi [10] constructed finite-dimensional chain strategies approaching $beta_infinity approx 0.250875384514$ and conjectured non-attainment in any finite dimension—proved and formalized in Lean 4 by Pauwels in August 2026 [11]. In December 2026, Falconi [12] proved exactly that $beta_2 = beta_3 = beta_4 = 1/4$, certified that open-chain strategies with at most 11 Schmidt coefficients stay $lt.eq 1/4 - 10^(-4)$, and constructed an explicit rational $d = 12$ Pál–Vértesi chain witness exceeding $1/4 + 6 times 10^(-5)$, narrowing the first general dimension strictly beating $1/4$ to $5 lt.eq d_("thresh") lt.eq 12$.

This companion report documents our open-source verification and search suite (`kitdev-ai/ks31-quantum-contextuality-lean`, `v0.1.0`), pairing *zero-axiom-compromise Lean 4.36.0 formalization* with *GPU-accelerated continuous-to-algebraic search* across both problems:
- A sound, kernel-checked Lean 4.36.0 KS verifier over computable algebraic rings (`KS31/AlgebraicRings.lean`, `KS31/KS31Verifier.lean`, `KS31/Benchmarks.lean`);
- A machine-checked proof of the *1-Seed Complex-to-Real Collapse Theorem* (`KS31/ComplexCollapse.lean`), establishing an exact structural filter (`num_seeds >= 2`) for complex KS searches;
- A three-stage GPU Cross-Product Propagation DAG engine (`ks31_gpu/`) validated on four classic KS benchmarks, an 11-lattice MUS harvest ($2,502$ unique MUSes), and 564 GPU-screened graphs across $n = 19 dots.c 30$;
- An independent zero-trust Lean 4.36.0 rational $d = 12$ certificate (`KS31/I3322Cert.lean`) paired with unconstrained (non-chain) real and complex GPU seesaw sweeps and fixed-rank Grassmannian L-BFGS explorations across $d = 2 dots.c 12$ (`i3322_hunt/`).

= Sound Lean 4.36.0 Kochen–Specker Verifier

To eliminate floating-point rounding ambiguity and external SAT oracle trust, we architect our formal verifier around two principles: (i) *computable algebraic rings with proved-injective homomorphisms into $RR$ and $CC$*, and (ii) *total unit-propagating DPLL refutation trees checked inside Lean's kernel via `decide`* (never `native_decide`).

== Computable Algebraic Rings (`KS31/AlgebraicRings.lean`)

We implement three exact `CommRing` structures with `DecidableEq`:
- `QuadInt d` representing $ZZ[sqrt(d)] = {a + b sqrt(d)}$ with homomorphism `toRealHom : QuadInt d ->+* R`, proved injective (`toRealHom_injective`) whenever `Irrational (Real.sqrt d)`.
- `BiquadInt d₁ d₂` representing $ZZ[sqrt(d_1), sqrt(d_2)]$, proved injective when $sqrt(d_1), sqrt(d_2), sqrt(d_1 d_2)$ are irrational (provided as reusable verifier infrastructure for Wave 2 biquadratic lattices).
- `ComplexQuadInt d` representing $ZZ[i, sqrt(d)]$ with exact conjugation `conj` and injective star-preserving homomorphism `toComplexHom : ComplexQuadInt d ->+* C`.

Because each homomorphism is injective, verifying $v_i times v_j != 0$ in the discrete ring via `decide` rigorously proves pairwise non-collinearity ($forall alpha, v_i != alpha dot.c v_j$) in $RR^3$ or $CC^3$.

== Refutation Checker & Master Bridge (`KS31/KS31Verifier.lean`)

An orthogonality specification `KSGraph n` stores undirected orthogonal edges and triads on `Fin n`. A noncontextual valuation `Is010Coloring G c` assigns `Fin n -> Bool` with no two adjacent `true` vertices and at least one `true` vertex per triad. We define an inductive proof certificate `RefutationTree n` with constructors `conflictEdge`, `conflictTri`, `propEdge`, `propTri`, and `branch`, checked by a total Boolean evaluator `verifyRefutation`. Structural induction proves `verifyRefutation_sound` and `uncolorable_of_refutation`. Combining this with `checkRealGeometry` / `checkComplexGeometry` yields the master theorems `isKSSetReal_of_cert` and `isKSSetComplex_of_cert`.

#place(
  top + center,
  scope: "parent",
  float: true,
  [
    #figure(
      image("figures/fig1_dag_collapse_and_complex_theorem.svg", width: 99%),
      caption: [
        *(a)* Cross-Product Propagation DAG reduction from naive ray degrees of freedom ($2n$) to effective optimization dimension $d_("eff")$ on all four Validation Gate 0 benchmarks (CK31 [3], Schütte 33 [16], Peres 33 [2], Penrose 33 [13, 14]), with exact total recovery wall-clock times (raw adjacency only) and seed counts.
        *(b)* Schematic of the machine-checked *1-Seed Complex-to-Real Collapse Theorem* (`KS31/ComplexCollapse.lean`): any 1-seed DAG is mapped into $RR^3$ by unitary frame alignment $W in U(3)$ and diagonal phase gauge $U in U(1)^3$, whereas escaping $RR^3$ with a non-real Bargmann invariant [15] requires $gt.eq 2$ independent seed rays.
      ],
    ) <fig1>
    #v(0.15em)
  ]
)

== Certified Benchmarks & Bargmann Witness (`KS31/Benchmarks.lean`)

We certify three classic 3D KS benchmarks directly in Lean 4.36.0 (Table 1):
1. *Conway–Kochen 31* (`ck31_isKSSetReal`): 31 rays in $ZZ^3 arrow.r.hook RR^3$, 71 orthogonal edges, 17 triads, DPLL refutation tree of 15 decision/conflict nodes (184 total refutation steps).
2. *Peres 33* (`peres33_isKSSetReal`): 33 rays in $ZZ[sqrt(2)]^3 arrow.r.hook RR^3$, 72 edges, 16 triads, 47 decision/conflict nodes (471 total refutation steps).
3. *Penrose 33* (`penrose33_isKSSetComplex`): 33 complex rays in $ZZ[i, sqrt(2)]^3 arrow.r.hook CC^3$ (Gould–Aravind representation [13, 14]), isomorphic graph (72 edges, 16 triads). We formalize the 3-ray Bargmann invariant [15] $Delta_3(u,v,w) = chevron.l u, v chevron.r chevron.l v, w chevron.r chevron.l w, u chevron.r$, prove `bargmann3_im_eq_zero_of_real_unitary` (real-unitarily equivalent triples have $Im Delta_3 = 0$), and prove `penrose33_bargmann_im_ne_zero` on triple $(0, 5, 17)$ where $Im Delta_3 = -sqrt(2) != 0$.

#place(
  bottom + center,
  scope: "parent",
  float: true,
  [
    #v(0.12em)
    #figure(
      {
        set text(size: 7.55pt)
        table(
          columns: (2.3fr, 1.35fr, 2.25fr, 0.9fr),
          inset: (x: 4.3pt, y: 2.9pt),
          stroke: (x, y) => if y == 0 { (top: 1pt + rgb("#1B365D"), bottom: 0.7pt + rgb("#1B365D")) } else { (bottom: 0.35pt + luma(215)) },
          fill: (_, y) => if y == 0 { rgb("#EEF3F9") } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
          align: (left, left, left, center),
          [*Flagship Theorem (`KS31.*`)*], [*Module*], [*Certified Mathematical Statement*], [*Axioms*],
          [`ck31_isKSSetReal`], [`Benchmarks`], [Conway–Kochen 31 ($31,71,17$) in $ZZ^3 arrow.r.hook RR^3$], [Std 3 only],
          [`peres33_isKSSetReal`], [`Benchmarks`], [Peres 33 ($33,72,16$) in $ZZ[sqrt(2)]^3 arrow.r.hook RR^3$], [Std 3 only],
          [`penrose33_isKSSetComplex`], [`Benchmarks`], [Penrose 33 ($33,72,16$) in $ZZ[i,sqrt(2)]^3 arrow.r.hook CC^3$], [Std 3 only],
          [`penrose33_bargmann_im_ne_zero`], [`Benchmarks`], [Triple $(0,5,17)$: $Im Delta_3 = -sqrt(2) != 0$ (non-real)], [Std 3 only],
          [`one_seed_complex_dag_realizable_in_R3`], [`ComplexCollapse`], [1-seed $CC^3$ propagation DAG $=> RR^3$ realization], [Std 3 only],
          [`complex_escaping_R3_requires_two_seeds`], [`ComplexCollapse`], [$CC^3$ realizable $and$ non-$RR^3$ $=>$ `IsEmpty (OneSeedDAG G)`], [Std 3 only],
          [`i3322_d2_attains_quarter`], [`I3322Cert`], [Exact qubit ($d=2$) strategy attaining $I_(3322) = 1/4$], [Std 3 only],
          [`i3322_d12_gt_sharp`], [`I3322Cert`], [Exact rational $d=12$ projectors: $I_(3322) > 0.2500635$], [Std 3 only],
          [`i3322_d12_gt_quarter`], [`I3322Cert`], [Corollary: $beta_(12)(I_(3322)) > 1/4$ over $RR^(12) times.o RR^(12)$], [Std 3 only],
        )
      },
      caption: [Audit of all nine flagship Lean 4.36.0 theorems (`lake build KS31`, 6,384 jobs, 0 errors). Every theorem depends solely on Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) with 0 `sorry`, 0 custom axioms, and 0 `native_decide`.],
    ) <tab1>
  ]
)

= The 1-Seed Complex-to-Real Collapse Theorem

During our Stream 3 GPU search for complex $CC^3$ realizations of 010-uncolorable graphs in the real-blocked window $n in [19, 24]$, we observed a striking diagnostic: almost every low-residual candidate produced identical minimum orthogonality error in $CC^3$ and $RR^3$ to eight decimal places. Analyzing the compiled cross-product DAGs exposed an exact algebraic obstruction, which we formally proved in `KS31/ComplexCollapse.lean`.

== Hermitian Cross-Product Propagation DAGs

In $CC^3$ with Hermitian inner product $chevron.l u, v chevron.r = sum_(k=0)^2 u_k^* v_k$, define the conjugate cross product `conjCross u v` $= overline(u times v)$, which satisfies $chevron.l u, overline(u times v) chevron.r = chevron.l v, overline(u times v) chevron.r = 0$. Whenever $u, v in CC^3$ are non-collinear ($u times v != 0$), the orthogonal complement is one-dimensional (`eq_smul_conjCross_of_orth`): any $w perp u, v$ satisfies $w = alpha dot.c overline(u times v)$ for some $alpha in CC$.

A *1-seed cross-product propagation DAG* (`OneSeedDAG G`) on an orthogonality graph $G$ consists of:
1. A mutually orthogonal frame triad $(t_0, t_1, t_2)$ in $G$;
2. At most one free seed vertex `seed : Option (Fin n)`;
3. A valid topological sequence of propagation steps $(v_m; p_(m,1), p_(m,2))$ where both distinct parents are already placed and orthogonal to $v_m$, covering every vertex of $G$.

== Formal Statement and Proof Mechanism

#thmbox("Theorem 1 (1-Seed Complex-to-Real Collapse, KS31/ComplexCollapse.lean)")[
  Let $G = (V, E)$ be an orthogonality graph admitting a `OneSeedDAG G`. If $V : "Fin" n -> CC^3$ is any faithful Hermitian-orthogonal realization of $G$ (`IsFaithfulComplexEmbedding G V`), then there exists a faithful purely real realization $R : "Fin" n -> RR^3$ (`IsFaithfulRealEmbedding G R`).
]

*Proof structure (machine-checked).* The Lean proof proceeds in five exact steps:
1. *Unitary frame alignment* (`exists_unitary_align_frame`): Construct $W in U(3)$ with rows $W_(a,k) = norm(V(t_a))^(-1) V(t_a)_k^*$, mapping each frame ray $V(t_a)$ onto a positive multiple of the standard real basis vector $e_a$ while preserving `complexDot`, non-zero vectors, and non-collinearity.
2. *Diagonal phase gauge* (`exists_diagUnitary_makes_real`): If a single seed $s$ is present, define a diagonal unitary $U = "diag"(u_0, u_1, u_2) in U(1)^3$ by $u_k = (W V(s))_k^* / abs((W V(s))_k)$ (or $1$ if zero). Then $U W V(s) in RR_(gt.eq 0)^3$ has zero imaginary parts, while $U$ preserves the standard axes $e_a$ up to phase.
3. *Gauge invariance & equivariance* (`complexDot_diagAct`, `conjCross_diagAct`): The transformed realization $V'(i) = U W V(i)$ remains a faithful complex embedding of $G$, and `conjCross (U v) (U w) = (det U)^(-1) U (conjCross v w)`.
4. *Closure of real rays under `conjCross`* (`isRealRay_conjCross`): Call $v in CC^3$ a *real ray* (`IsRealRay v`) if $v = alpha dot.c r$ for $alpha in CC^*$ and $r in RR^3$. If $u, w$ are real rays, then $overline(u times w) = (alpha beta)^* (r_1 times r_2)$ is again a real ray.
5. *Topological DAG induction* (`dag_preserves_isRealRay`): All initial vertices (triad + seed) are real rays in $V'$. By `eq_smul_conjCross_of_orth`, every propagated vertex is a nonzero scalar multiple of `conjCross` of two earlier real rays, hence a real ray. Extracting the underlying real representatives $R(i) in RR^3$ yields a faithful real realization of $G$ (unitarily equivalent to $V$ via $U W$ and ray phases constructed internally). #h(1fr) $square$

#thmbox("Corollary 1 (Complex Escape Requires ≥ 2 Seeds)", accent: rgb("#6A3D9A"), bg: rgb("#FAF5FC"))[
  If $G$ is faithfully realizable in $CC^3$ yet *not* faithfully realizable in $RR^3$, then `IsEmpty (OneSeedDAG G)`: every cross-product propagation DAG of $G$ requires at least two independent seed rays beyond the frame triad (`complex_escaping_R3_requires_two_seeds`).
]

This explains both our empirical benchmarks and our search diagnostics: CK31 [3] and Schütte 33 [16] have `num_seeds = 1` ($d_("eff") = 2$) and are necessarily real-collapsible, whereas Peres 33 [2] and Penrose 33 [13, 14] have `num_seeds = 2` ($d_("eff") = 3$ in $RR^3$, $d_("eff") = 4$ in $CC^3$), permitting Penrose 33's one-parameter complex family with non-real Bargmann phase (@fig1).

= GPU Cross-Product DAG Engine & Search

Our search engine (`ks31_gpu/`) addresses the inverse geometric realization problem: given *only* a raw $C_4$-free 010-uncolorable adjacency graph $G$, determine whether $G$ embeds faithfully in $RR^3$ or $CC^3$, and if so, recover exact algebraic coordinates.

== Three-Stage Realization Pipeline

1. *Minimal-DOF DAG Compiler (`dag_compiler.py`):* Exhaustively evaluates candidate frame triads and greedy topological cross-product closures, fixing $U(1)^2$ diagonal phase gauge on the first seed ray and minimizing $(d_("eff"), "non_orth_cross", "max_depth")$. This collapses CK31 from $62 arrow 2$ DOF, Schütte 33 from $66 arrow 2$, Peres 33 from $66 arrow 3$, and Penrose 33 in $CC^3$ from $66 arrow 4$, leaving only $|E_("res")| in [12, 15]$ residual orthogonality constraints.
2. *Batched GPU Optimizer (`gpu_embedder.py`):* Runs 8,192 parallel FP32 Adam trajectories in Gate 0 (4,096 trajectories per graph in Streams 2 & 3 screening, with zero-bias hinge repulsion preventing ray collapse) followed by 128 parallel FP64 batched Levenberg–Marquardt refinements. Peak VRAM remained tiny across all Wave 1 runs (379.64 MB in Gate 0; 158.2 MB in Streams 2 & 3), with a dynamic device-aware memory floor ensuring portability across consumer 8–12 GB GPUs and large workstations alike.
3. *120-Digit Polisher & PSLQ Algebraic Snapper (`algebraic_snapper.py`):* Refines converged GPU solutions via 120-digit `mpmath` Gauss–Newton (detecting continuous-family nullspaces and slicing onto exact algebraic points), snaps coordinates via PSLQ over quadratic/complex rings, and symbolically certifies exact zero dot products, pairwise non-collinearity, 010-uncolorability, and non-real Bargmann witnesses in SymPy.

== Validation Gate 0: 4/4 Exact Recovery Without Coordinate Hints

Starting from *raw adjacency lists only*, the pipeline achieved 100% pass rate across all four benchmarks—CK31 [3], Peres 33 [2], Penrose 33 [13, 14], and Schütte 33 [16]—in under $13" s"$ each (Table 2), polishing residuals to $10^(-107)$–$10^(-108)$ and automatically detecting Penrose 33's 1D continuous family (`nullity = 1, rank = 3/4`) to snap an exact $ZZ[i, sqrt(2)]^3$ realization with certified Bargmann witness $(0,5,17) arrow -4i$. Because Penrose 33 belongs to a one-parameter continuous complex family (`nullity = 1`) and the unnormalized Bargmann invariant depends on both the algebraic slice point and ray scaling, this Gate 0 slice yields $Delta_3 = -4i$ on triple $(0,5,17)$, whereas the canonical Gould–Aravind rays formalized in `KS31/Benchmarks.lean` yield $Delta_3 = 1 - i sqrt(2)$ (both strictly non-real).

#place(
  top + center,
  scope: "parent",
  float: true,
  [
    #figure(
      {
        set text(size: 7.55pt)
        table(
          columns: (auto, auto, auto, auto, auto, auto, auto, auto, auto),
          inset: (x: 3.9pt, y: 2.9pt),
          stroke: (x, y) => if y == 0 { (top: 1pt + rgb("#1B365D"), bottom: 0.7pt + rgb("#1B365D")) } else { (bottom: 0.35pt + luma(215)) },
          fill: (_, y) => if y == 0 { rgb("#EEF3F9") } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
          align: (left, center, center, right, right, right, right, right, left),
          [*Benchmark*], [*Space*], [$(n, |E|, |T|)$], [*DPLL*], [$d_("eff")$], [*Seeds*], [*Total (s)*], [*120-Digit Polish*], [*Snapped Ring & Status*],
          [*CK31*], [$RR^3$], [$(31, 71, 17)$], [15], [2], [1], [3.830], [$6.37 times 10^(-108)$], [$ZZ[sqrt(2)]$ (rot. $ZZ^3$), PASS],
          [*Peres 33*], [$RR^3$], [$(33, 72, 16)$], [47], [3], [2], [2.576], [$3.12 times 10^(-107)$], [$ZZ[sqrt(2)]$, PASS],
          [*Penrose 33*], [$CC^3$], [$(33, 72, 16)$], [47], [4], [2], [12.260], [$6.59 times 10^(-108)$], [$ZZ[i,sqrt(2)]$ ($Delta_3 = -4i$), PASS],
          [*Schütte 33*], [$RR^3$], [$(33, 76, 20)$], [15], [2], [1], [1.046], [$3.59 times 10^(-108)$], [$ZZ$, PASS],
        )
      },
      caption: [Validation Gate 0 results (`ks31_gpu/results/gate0_results.json`) from raw adjacency only. All 4/4 converged `128/128` LM trajectories to GPU max orthogonality error $lt.eq 2.22 times 10^(-16)$ and passed exact symbolic zero-edge, distinctness, and 010-uncolorability checks (peak VRAM 379.64 MB; DPLL reports decision/conflict nodes).],
    ) <tab2>
    #v(0.15em)
  ]
)

#place(
  top + center,
  scope: "parent",
  float: true,
  [
    #figure(
      image("figures/fig3_lattice_and_search_landscape.svg", width: 99%),
      caption: [
        *(a)* Stream 1 non-$ZZ^3$-shadow MUS harvest across nine irrational and complex algebraic lattices (excluding $ZZ^3$ $"norm"^2 in {5, 6}$ rays), automatically rediscovering Cabello's 2025 _PRL_ 33-vector, 14-triad record [8] in $ZZ[omega]^3$, Peres 33 [2], Penrose 33 [13], and Schütte 33 [16].
        *(b)* Best-seen continuous orthogonality residuals across 564 GPU-screened graphs ($n = 19 dots.c 30$) from separate Stream 2 $RR^3$ and $CC^3$ MAP-Elites search pools (unpaired graph populations for $n in [25, 30]$; paired $RR^3$ control on top candidates in Stream 3 $n in [19, 24]$). Because Theorem 1 collapses every 1-seed ($d_("eff") = 2$) graph to $RR^3$, the lower $CC^3$-pool minimum at $n = 27$ ($0.5783, d_("eff") = 2$) reflects a distinct 1-seed graph explored by the separate $CC^3$ MAP-Elites branch rather than a complex-vs-real gap.
      ],
    ) <fig3>
    #v(0.15em)
  ]
)

== Stream 1: Algebraic Lattice MUS Harvest (`stream1_lattice_mus.py`)

We constructed exact integer-arithmetic projective ray pools and Gram matrices across 11 real and complex lattices ($ZZ^3$ $"norm"^2 lt.eq 18$ and $26$, $ZZ[sqrt(2)]^3$, $ZZ[sqrt(3)]^3$, $ZZ[phi]^3$, $ZZ[sqrt(5)]^3$, $ZZ[i]^3$, $ZZ[omega]^3$, $ZZ[i,sqrt(2)]^3$, $ZZ[i,sqrt(3)]^3$, $ZZ[sqrt(-2)]^3$), pruned iteratively to minimum degree $delta gt.eq 3$ and triangle degree $gt.eq 1$, and extracted minimal unsatisfiable subsets (MUSes) via CaDiCaL assumption cores, hitting-set diversification, and Destroy-and-Repair LNS.

Across all 11 lattices we harvested *2,502 unique MUSes* with *0 hits of size $n lt.eq 30$*. Every lattice containing $ZZ^3$ hit CK31 ($n = 31, |E| = 71, |T| = 17$) in full-lattice mode. Crucially, a *non-$ZZ^3$-shadow pass* excluding $ZZ^3$ $"norm"^2 in {5,6}$ rays forced genuinely irrational/complex cores and automatically rediscovered (@fig3, panel a):
- *Cabello's 2025 PRL record* ($n = 33, |E| = 78, |T| = 14$ complete bases [8]) inside the Eisenstein lattice $ZZ[omega]^3$;
- *Peres 33 / Penrose 33* ($n = 33, |E| = 72, |T| = 16$) inside $ZZ[sqrt(2)]^3$, $ZZ[i]^3$, and $ZZ[sqrt(-2)]^3$;
- *Schütte 33* ($n = 33, |E| = 76, |T| = 20$ [16]) inside $ZZ[i,sqrt(2)]^3$ and $ZZ[i,sqrt(3)]^3$;
- Genuine larger cores in $ZZ[sqrt(3)]^3$ ($37$v/$84$e/$16$t), icosahedral $ZZ[phi]^3$ ($67$v/$163$e/$33$t), and $ZZ[sqrt(5)]^3$ ($71$v/$169$e/$35$t).

== Streams 2 & 3: CEGAR SAT + GPU MAP-Elites (`stream2_3_gpu_search.py`)

Combining seeded $C_4$-free contractions from all four record seeds (CK31, Peres 33, Schütte 33, and auto-harvested Cabello 33), $H$-equivariant CEGAR SAT synthesis over $H in {C_2, C_3, C_4, C_5, D_2, D_3, D_4}$ (`sat_graph_gen.py`), and 2 generations of GPU-guided MAP-Elites evolution, we generated *897 unique valid* ($C_4$-free, 2-connected, $delta gt.eq 3$, all-in-triangle, 010-uncolorable) graphs: 724 in $n in [25, 30]$, 173 in $n in [19, 24]$, and 0 at $n = 18$ (consistent with [4]).

We screened *564 full GPU embeddings* ($564 times 4,096 approx 2.31$M parallel trajectories) in $636.98" s"$ (`158.2 MB` peak VRAM; Table 3, @fig3, panel b):
- *Stream 2 ($RR^3$, $n = 25 dots.c 30$):* 228 tested, 0 hits, best `max_orth = 0.5903` ($n = 28$, `map_elites(D3)`).
- *Stream 2 ($CC^3$, $n = 25 dots.c 30$):* 201 tested, 0 hits, best `max_orth = 0.5783` ($n = 27$, $d_("eff") = 2$, `map_elites(D2)` — a distinct 1-seed graph from the unpaired $CC^3$ pool).
- *Stream 3 ($CC^3$, $n = 19 dots.c 24$):* 109 tested, 0 hits, best `max_orth = 0.6141` ($n = 22$, `cegar_D3`), matching the 26-graph paired $RR^3$ control (`0.6141`).

MAP-Elites monotonically improved best continuous residuals across generations ($RR^3$: $0.6140 arrow 0.6139 arrow 0.5903$; $CC^3$: $0.6141 arrow 0.5818 arrow 0.5783$). However, the persistent $0.58$–$0.99$ gap reveals sharp topological non-realizability on unconstrained combinatorial graphs and directly motivates enforcing `num_seeds >= 2` plus geometric blocking clauses in Wave 2.

#figure(
  {
    set text(size: 7.35pt)
    table(
      columns: (1.25fr, 0.85fr, 0.72fr, 0.45fr, 1.05fr),
      inset: (x: 2.8pt, y: 2.7pt),
      stroke: (x, y) => if y == 0 { (top: 1pt + rgb("#1B365D"), bottom: 0.7pt + rgb("#1B365D")) } else { (bottom: 0.35pt + luma(215)) },
      fill: (_, y) => if y == 0 { rgb("#EEF3F9") } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
      align: (left, center, right, right, right),
      [*Stream*], [*Range*], [*Pool*], [*Runs*], [*Best `max_orth`*],
      [Stream 1 (11 lat.)], [Algebraic], [2,502], [11], [0 (31v; 33v/14t)],
      [Stream 2 ($RR^3$)], [$n in [25, 30]$], [724], [228], [0.5903 ($n=28$)],
      [Stream 2 ($CC^3$)], [$n in [25, 30]$], [724], [201], [0.5783 ($n=27$)],
      [Stream 3 ($CC^3$)], [$n in [19, 24]$], [173], [109], [0.6141 ($n=22$)],
      [Stream 3 ($RR^3$ ctrl)], [$n in [19, 24]$], [173], [26], [0.6141 ($n=22$)],
    )
  },
  caption: [Summary of Wave 1 search coverage (`ks31_gpu/results/WAVE1_REPORT.md`). Zero KS hits of size $n lt.eq 30$ were found across 2,502 lattice MUSes and 564 GPU-screened graphs.],
) <tab3>

= $I_(3322)$ Local-Dimension Sweep & Lean 4 Certificate

We adopt the standard Collins–Gisin / Pál–Vértesi / Falconi convention [9, 10, 12] for projective ${0, 1}$-valued observables $A_1, A_2, A_3$ and $B_1, B_2, B_3$ acting on $cal(H)_A times.o cal(H)_B$ of local dimension $d$:
$ I_(3322) &= -A_1 - 2 B_1 - B_2 + A_1(B_1 + B_2 + B_3) \
           &quad + A_2(B_1 + B_2 - B_3) + A_3(B_1 - B_2). $
The local hidden-variable bound is $0$, the qubit ($d = 2$) optimum is $1/4$, and the infinite-dimensional Pál–Vértesi supremum $beta_infinity approx 0.250875384514$ is unattained in finite dimension (Pauwels, Lean 4 [11]). Falconi [12] established three exact milestones: (a) $beta_2 = beta_3 = beta_4 = 1/4$, (b) an exact certificate showing open-chain strategies with $d lt.eq 11$ Schmidt coefficients achieve at most $1/4 - 10^(-4)$, and (c) an explicit rational $d = 12$ Pál–Vértesi chain witness exceeding $1/4 + 6 times 10^(-5)$.

#place(
  top + center,
  scope: "parent",
  float: true,
  [
    #figure(
      image("figures/fig2_i3322_dimension_curve.svg", width: 99%),
      caption: [
        *(a)* Exact $I_(3322)$ quantum value sweep across local dimensions $d = 2 dots.c 12$ (`i3322_hunt/i3322_sweep_results.json`): unconstrained real and complex GPU seesaw sweeps sit flat on the qubit ceiling $1/4 = 0.250000$ across $d = 2 dots.c 11$, while the 1D brickwork chain climbs monotonically from $0.207107$ ($d = 2$) to $0.249855$ ($d = 11$, consistent with Falconi's $lt.eq 1/4 - 10^(-4)$ open-chain bound [12]) and crosses $1/4$ at $d = 12$ ($0.25006437$).
        *(b)* Zoomed margin $(I_(3322) - 1/4) times 10^4$ over $d = 8 dots.c 12$, displaying the $d = 12$ crossing and our independent Lean-4-certified rational lower bound ($> +0.635 times 10^(-4)$).
      ],
    ) <fig2>
    #v(0.15em)
  ]
)

== Unconstrained GPU Seesaw & Brickwork Chain Sweep ($d = 2 dots.c 12$)

To explore whether *unconstrained* (non-chain) strategies surpass $1/4$ in the remaining $d in [5, 11]$ window, we evaluated every dimension $d in {2, dots.c, 12}$ in `i3322_hunt/hunt_i3322_dim.py` ($273.1" s"$ total) via four complementary optimizers:
1. *Batched Real Seesaw:* 256–1,024 random restarts of 250 alternating exact eigensolves over $RR^d times.o RR^d$;
2. *Batched Complex Seesaw:* 128–512 random restarts over $CC^d times.o CC^d$;
3. *1D Brickwork Chain Optimization:* Exact BFGS optimization of block-$2 times 2$ alternating even/odd bond projectors across six boundary conditions (reproducing the open-chain ascent below Falconi's $1/4 - 10^(-4)$ bound for $d lt.eq 11$ and crossing at $d = 12$);
4. *Fixed-Rank Grassmannian/Stiefel L-BFGS Escape ($d = 5 dots.c 12$):* Real and complex Riemannian perturbations initialized from the optimal brickwork chain at fixed projector ranks to test local escapes outside the chain ansatz (not run for $d = 2, 3, 4$, where $beta_d = 1/4$ is proved [12]).

As summarized in Table 4 and @fig2, zero real or complex restarts and zero fixed-rank L-BFGS perturbations beat $1/4$ for any $d in {2, dots.c, 11}$—all unconstrained optima remain locked at $0.250000000000$ (within IEEE-754 FP64 roundoff $lt.eq 4.4 times 10^(-15)$). At $d = 12$, the brickwork chain ($0.250064365191$), complex seesaw ($0.250064365191$), and Grassmannian L-BFGS ($0.250064365191$) cross $1/4$ by $+6.437 times 10^(-5)$. *Narrow-basin caveat:* Even at $d = 12$—where a real violation $> 1/4$ is proved to exist—unconstrained real seesaw scored `0/256` hits above $1/4$ and complex seesaw scored only `1/128` (`0.78%`). Consequently, observing `0/256` real and `0/128` complex hits at $d = 11$ (or `0` hits across $d = 5 dots.c 10$) constitutes empirical evidence rather than a proof against narrow-basin non-chain strategies in $d in [5, 11]$.

#figure(
  {
    set text(size: 6.9pt)
    table(
      columns: (auto, 1fr, 1fr, 1fr, 1fr),
      inset: (x: 2.2pt, y: 2.45pt),
      stroke: (x, y) => if y == 0 { (top: 1pt + rgb("#1B365D"), bottom: 0.7pt + rgb("#1B365D")) } else { (bottom: 0.35pt + luma(215)) },
      fill: (_, y) => if y == 0 { rgb("#EEF3F9") } else if y == 11 { rgb("#E8F5E9") } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
      align: (right, right, right, right, right),
      [$d$], [*Real Seesaw*], [*Cplx Seesaw*], [*Chain Opt*], [*L-BFGS Esc.*],
      [2], [0.250000000000], [0.250000000000], [0.207106781187], [—],
      [3], [0.250000000000], [0.250000000000], [0.233174667667], [—],
      [4], [0.250000000000], [0.250000000000], [0.241055958562], [—],
      [5], [0.250000000000], [0.250000000000], [0.244655619561], [0.244655619561],
      [6], [0.250000000000], [0.250000000000], [0.246641028212], [0.246641028212],
      [7], [0.250000000000], [0.250000000000], [0.247854407750], [0.250000000000],
      [8], [0.250000000000], [0.250000000000], [0.248646712480], [0.248646712480],
      [9], [0.250000000000], [0.250000000000], [0.249189102665], [0.249189102665],
      [10], [0.250000000000], [0.250000000000], [0.249573929660], [0.250000000000],
      [11], [0.250000000000], [0.250000000000], [0.249854747268], [0.250000000000],
      [*12*], [0.250000000000], [*0.250064365191*], [*0.250064365191*], [*0.250064365191*],
    )
  },
  caption: [Exact $I_(3322)$ sweep across $d = 2 dots.c 12$ (`i3322_hunt/i3322_sweep_results.json`, rounded to 12 decimals). All `0.250000000000` entries agree with $1/4$ to within FP64 roundoff ($lt.eq 4.4 times 10^(-15)$). `—` marks $d = 2, 3, 4$ where L-BFGS escape was not run ($beta_(2..4) = 1/4$ proved in [12]). At $d = 12$, real seesaw hit `0/256` and complex seesaw hit `1/128`.],
) <tab4>

== Independent Lean 4 Rational $d = 12$ Certificate (`KS31/I3322Cert.lean`)

Complementing Falconi's rational $d = 12$ chain witness [12] with a zero-trust, kernel-verified formal proof over the full $12^2 = 144$-dimensional space $RR^(12) times.o RR^(12)$, we snap every brickwork rotation angle $theta$ via a rational tangent $tan theta approx q/p$, yielding an *exact* rank-1 orthogonal projector over $QQ$:
$ P(p, q, sigma) = 1/(p^2 + q^2) mat(p^2, sigma p q; sigma p q, q^2), quad sigma in {+1, -1}, $
which satisfies $P^T = P$ and $P^2 = P$ algebraically with zero square roots (`evenBlock12_isRealProjector`, `oddBlock12_isRealProjector`).

Our Lean 4 certificate fixes six even-bond pairs `evenPQs12` $= [(19,9), (23,6), (4,1), (33,8), (13,3), (31,6)]$, five odd-bond pairs `oddPQs12` $= [(45,149), (34,135), (44,179), (49,206), (52,237)]$, boundary conditions `b0 = 1` on $B_2$ (all other boundary entries $0$), half-angle $(1,1)$ blocks for $A_3, B_3$, and the diagonal Schmidt state $|psi chevron.r = sum_(k=0)^(11) s_k |k, k chevron.r$ with integer amplitudes
$ s = (356, 399, 400, 372, 338, 304, 268, 232, 196, 159, 120, 78), $
having exact squared norm `stateNormSq d12State = 1,000,810`.

We decompose the full four-index tensor contraction `i3322Expect` over $RR^(12) times.o RR^(12)$ into 12 diagonal site terms, 6 even-bond terms, and 5 odd-bond terms (`d12_expect_eq`), bound each rational term from below with `norm_num`, and certify:

#thmbox("Theorem 2 (Exact d = 12 I3322 Violation, KS31/I3322Cert.lean)", accent: rgb("#2E7D32"), bg: rgb("#F1F8F2"))[
  There exist six real orthogonal projectors $A_1, A_2, A_3, B_1, B_2, B_3 in RR^(12 times 12)$ (`IsRealProjector`) and a nonzero bipartite state $psi in RR^(12) times.o RR^(12)$ satisfying
  $ "i3322Value"(A_1, A_2, A_3, B_1, B_2, B_3, psi) > 1/4 + 635/10^7 = 0.2500635 > 1/4. $
  *(Exact rational quotient: $0.250063554665$; theorems `i3322_d12_gt_sharp`, `i3322_d12_gt_quarter`; sanity check `i3322_d2_attains_quarter` proves exact $1/4$ at $d = 2$.)*
]

= Discussion & Wave 2 Roadmap

Our formal and computational results establish actionable structural constraints and zero-trust artifacts for next-wave attacks:

1. *3D Kochen–Specker Landscape ($25 lt.eq n_("min")(RR^3) lt.eq 31$):* While Conway–Kochen 31 remains unbeaten across 2,502 MUSes from 11 algebraic lattices and 564 GPU-screened graphs, our machine-checked *1-Seed Complex-to-Real Collapse Theorem* proves that any attempt to resurrect real-blocked graphs ($n in [19, 24]$) in $CC^3$—or discover a genuinely complex record below 31—*must* filter exclusively for multi-seed DAGs (`num_seeds >= 2`). Wave 2 will combine (i) cyclotomic and biquadratic lattices ($ZZ[zeta_5]^3, ZZ[zeta_8]^3, ZZ[i, phi]^3, ZZ[omega, sqrt(2)]^3$) and finite $"SU"(3)$ subgroups (Valentiner $3 A_6$, $Sigma(216 times 3)$, $Sigma(360 times 3)$), (ii) geometric-obstruction-aware CEGAR SAT forbidding small non-realizable subgraphs while enforcing `num_seeds >= 2`, and (iii) multi-graph batched Riemannian $(S^2)^n slash (CC PP^2)^n$ GPU kernels.

2. *$I_(3322)$ Dimension Threshold ($5 lt.eq d_("thresh") lt.eq 12$):* Building on Falconi's exact $beta_(2..4) = 1/4$ proof, open-chain ceiling ($lt.eq 1/4 - 10^(-4)$ for $d lt.eq 11$), and rational $d = 12$ witness [12], our independent zero-trust Lean 4.36.0 certificate formally pins $beta_(12)(I_(3322)) > 0.2500635 > 1/4$. Across $d = 5 dots.c 11$, our unconstrained real/complex seesaw and fixed-rank L-BFGS sweeps found no non-chain violation above $1/4$; however, given the narrow attraction basin at $d = 12$ (`0/256` real, `1/128` complex seesaw hits), settling $d in [5, 11]$ rigorously will require extending exact algebraic/SOS certification [12] beyond $d = 4$.

== Reproducibility & Artifact Map

All formal proofs, GPU search engines, sweep scripts, and JSON datasets are publicly released under Apache-2.0 (code) and CC-BY-4.0 (paper/reports) licenses at #link("https://github.com/kitdev-ai/ks31-quantum-contextuality-lean")[`github.com/kitdev-ai/ks31-quantum-contextuality-lean`] (tag `v0.1.0`, Table 5). Building the full Lean 4.36.0 verification suite requires only `lake exe cache get` followed by `lake build KS31`.

#figure(
  {
    set text(size: 7.3pt)
    set par(justify: false)
    table(
      columns: (1.4fr, 1.9fr),
      inset: (x: 3.4pt, y: 2.5pt),
      stroke: (x, y) => if y == 0 { (top: 1pt + rgb("#1B365D"), bottom: 0.7pt + rgb("#1B365D")) } else { (bottom: 0.35pt + luma(215)) },
      fill: (_, y) => if y == 0 { rgb("#EEF3F9") } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
      align: (left, left),
      [*Path*], [*Verified Deliverable*],
      [`KS31/AlgebraicRings.lean`], [`QuadInt`, `BiquadInt`, `ComplexQuadInt` + injectivity],
      [`KS31/KS31Verifier.lean`], [Sound DPLL `RefutationTree` + master bridges],
      [`KS31/Benchmarks.lean`], [CK31, Peres 33, Penrose 33 + Bargmann proof],
      [`KS31/ComplexCollapse.lean`], [1-Seed Complex-to-Real Collapse Theorem],
      [`KS31/I3322Cert.lean`], [Exact $d=2$ ($=1/4$) & $d=12$ ($>0.2500635$) certs],
      [`ks31_gpu/`], [DAG compiler, GPU LM, PSLQ snapper, Wave 1 data],
      [`i3322_hunt/`], [$d=2 dots.c 12$ real/complex seesaw + chain sweep],
    )
  },
  caption: [Repository artifact map for `kitdev-ai/ks31-quantum-contextuality-lean` (`v0.1.0`).],
) <tab5>

#thmbox("Verification & Quick-Start Checklist", accent: rgb("#1B365D"), bg: rgb("#F7F9FC"))[
  #set par(justify: false)
  1. *Lean 4.36.0 kernel check:* Run `lake exe cache get` then `lake build KS31` to verify all 5 modules (6,384 jobs, 0 errors, 0 `sorry`, 0 `native_decide`, 0 custom axioms).
  2. *Gate 0 & Wave 1 scripts:* Install `requirements.txt` (+ PyTorch), then run `python3 -m ks31_gpu.gate0_validate` ($< 13" s"$ each, $< 380" MB"$ VRAM), `stream1_lattice_mus`, or `stream2_3_gpu_search`.
  3. *$I_(3322)$ sweep:* `python3 i3322_hunt/hunt_i3322_dim.py` reproduces the $d = 2 dots.c 12$ sweep and compact rational snap (`0.25005619`, denominators $lt.eq (30, 120)$); `KS31/I3322Cert.lean` certifies the refined rational witness (`0.250063554665`, denominators up to $(52, 237)$, $s_("max") = 400$).
]

#colbreak()
#heading(level: 1, numbering: none)[References]
#set text(size: 7.45pt)
#set par(leading: 0.43em, hanging-indent: 1.4em)

[1] S. Kochen and E. P. Specker, "The Problem of Hidden Variables in Quantum Mechanics," _J. Math. Mech._, vol. 17, no. 1, pp. 59–87, 1967. doi: 10.1512/iumj.1968.17.17004.

[2] A. Peres, "Two simple proofs of the Kochen–Specker theorem," _J. Phys. A: Math. Gen._, vol. 24, no. 4, pp. L175–L178, 1991. doi: 10.1088/0305-4470/24/4/003.

[3] A. Peres, _Quantum Theory: Concepts and Methods_. Dordrecht: Kluwer Academic Publishers, 1995 (reports the Conway–Kochen 31-ray set in $RR^3$).

[4] F. Arends, J. Ouaknine, and C. W. Wampler, "On Searching for Small Kochen–Specker Vector Systems," in _WG 2011_, LNCS 6986, pp. 23–34, Springer, 2011. doi: `10.1007/978-3-642-25870-1_4`, arXiv:1111.3301.

[5] M. Kirchweger, T. Peitl, and S. Szeider, "Co-Certificate Learning with SAT Modulo Symmetries," in _Proc. IJCAI-23_, pp. 1944–1953, 2023. doi: 10.24963/ijcai.2023/216, arXiv:2306.10427.

[6] Z. Li, C. Bright, and V. Ganesh, "A SAT Solver and Computer Algebra Attack on the Minimum Kochen–Specker Problem," in _Proc. IJCAI 2024_, pp. 1898–1906, 2024. doi: 10.24963/ijcai.2024/210, arXiv:2306.13319.

[7] Z. Li and V. Ganesh, "Climbing the SkyLadder: A Certified Lower Bound of 25 for Kochen–Specker Sets in $RR^3$," arXiv:2611.35799 [quant-ph], Nov. 2026.

[8] A. Cabello, "The Simplest Kochen–Specker Set," _Phys. Rev. Lett._, vol. 135, no. 19, 190203, Nov. 2025. doi: 10.1103/PhysRevLett.135.190203.

[9] D. Collins and N. Gisin, "A relevant two qubit Bell inequality inequivalent to the CHSH inequality," _J. Phys. A: Math. Gen._, vol. 37, no. 5, pp. 1775–1787, 2004. doi: 10.1088/0305-4470/37/5/021.

[10] K. F. Pál and T. Vértesi, "Maximal violation of a bipartite three-setting, two-outcome Bell inequality using infinite-dimensional quantum systems," _Phys. Rev. A_, vol. 82, no. 2, 022116, 2010. doi: 10.1103/PhysRevA.82.022116.

[11] J. Pauwels, "The quantum supremum of the $I_(3322)$ Bell inequality is not attained in finite dimension," arXiv:2608.29734 [quant-ph], Aug. 2026 (`github.com/jefpauwels/i3322-lean`).

[12] M. Falconi, "The maximum of the $I_(3322)$ Bell inequality up to local dimension four is $1/4$," arXiv:2612.40716 [quant-ph], Dec. 2026.

[13] R. Penrose, "On Bell Non-Locality Without Probabilities: Some Curious Geometry," in _Quantum Reflections_, J. Ellis and D. Amati, Eds., Cambridge Univ. Press, pp. 1–27, 2000.

[14] E. Gould and P. K. Aravind, "Isomorphism Between the Peres and Penrose Proofs of the BKS Theorem in Three Dimensions," _Found. Phys._, vol. 40, no. 8, pp. 1096–1105, 2010. doi: 10.1007/s10701-010-9431-3, arXiv:0910.4227.

[15] V. Bargmann, "Note on Wigner's Theorem on Symmetry Operations," _J. Math. Phys._, vol. 5, no. 7, pp. 862–868, 1964. doi: 10.1063/1.1704188.

[16] J. Bub, "Schütte's Tautology and the Kochen–Specker Theorem," _Found. Phys._, vol. 26, no. 6, pp. 787–806, 1996. doi: 10.1007/BF02058633.
