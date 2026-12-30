import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Exact Lean 4 Certificate for the $I_{3322}$ Bell Inequality ($d = 2$ and $d = 12$)

We formalize the standard Collins–Gisin / Pál–Vértesi / Falconi (`arXiv:2612.40716`, Dec 2026)
$I_{3322}$ Bell operator for projective $\{0, 1\}$-valued measurements $A_1, A_2, A_3$ and
$B_1, B_2, B_3$ on $\mathbb{R}^d \otimes \mathbb{R}^d$:
$$I_{3322} = -A_1 - 2 B_1 - B_2
             + A_1(B_1 + B_2 + B_3) + A_2(B_1 + B_2 - B_3) + A_3(B_1 - B_2).$$

Certified theorems (ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`):
1. `i3322_d2_attains_quarter`: exact qubit ($d = 2$) projective strategy attaining $I_{3322} = 1/4$.
2. `isRealProjector_of_scaledInt`: general kernel-`decide` verifier certifying any
   integer-scaled rational projector `D⁻¹ • M` (`M : Matrix (Fin d) (Fin d) ℤ`).
3. `i3322_d12_gt_sharp` & `i3322_d12_gt_quarter`: exact rational $d = 12$ projective strategy
   certifying $\beta_{12}(I_{3322}) > 2500635 / 10000000 > 1/4 + 6.35 \times 10^{-5} > 1/4$
   over the full $12^2 = 144$-dimensional bipartite Hilbert space $\mathbb{R}^{12} \otimes \mathbb{R}^{12}$.
-/

set_option linter.style.longLine false

namespace KS31.I3322

open scoped BigOperators

/-! ### Exact Real Bipartite $I_{3322}$ Bell Operator -/

/-- A real orthogonal projector on `ℝ^d`: symmetric (`Pᵀ = P`) and idempotent (`P * P = P`). -/
def IsRealProjector {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P

/-- Squared Euclidean norm `⟨ψ | ψ⟩` of a bipartite state `ψ ∈ ℝ^d ⊗ ℝ^d`. -/
noncomputable def stateNormSq {d : ℕ} (ψ : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ψ i j * ψ i j

/-- Exact bipartite expectation `⟨ψ | (A ⊗ B) | ψ⟩` over `ℝ^d ⊗ ℝ^d`. -/
noncomputable def prodExpect {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (ψ : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
    ψ i j * A i k * B j l * ψ k l

/-- Unnormalized $I_{3322}$ Bell expectation `⟨ψ | I_{3322} | ψ⟩`. -/
noncomputable def i3322Expect {d : ℕ}
    (A₁ A₂ A₃ B₁ B₂ B₃ : Matrix (Fin d) (Fin d) ℝ) (ψ : Fin d → Fin d → ℝ) : ℝ :=
  - prodExpect A₁ 1 ψ
  - 2 * prodExpect 1 B₁ ψ
  - prodExpect 1 B₂ ψ
  + prodExpect A₁ B₁ ψ + prodExpect A₁ B₂ ψ + prodExpect A₁ B₃ ψ
  + prodExpect A₂ B₁ ψ + prodExpect A₂ B₂ ψ - prodExpect A₂ B₃ ψ
  + prodExpect A₃ B₁ ψ - prodExpect A₃ B₂ ψ

/-- Normalized quantum value `⟨ψ | I_{3322} | ψ⟩ / ⟨ψ | ψ⟩`. -/
noncomputable def i3322Value {d : ℕ}
    (A₁ A₂ A₃ B₁ B₂ B₃ : Matrix (Fin d) (Fin d) ℝ) (ψ : Fin d → Fin d → ℝ) : ℝ :=
  i3322Expect A₁ A₂ A₃ B₁ B₂ B₃ ψ / stateNormSq ψ

/-- Diagonal bipartite state `|ψ⟩ = ∑_k s_k |k⟩ ⊗ |k⟩` in `ℝ^d ⊗ ℝ^d`. -/
def diagState {d : ℕ} (s : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => if i = j then s i else 0

lemma stateNormSq_diagState {d : ℕ} (s : Fin d → ℝ) :
    stateNormSq (diagState s) = ∑ i : Fin d, s i * s i := by
  unfold stateNormSq diagState
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma prodExpect_diagState {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) :
    prodExpect A B (diagState s) =
      ∑ i : Fin d, ∑ k : Fin d, s i * A i k * B i k * s k := by
  unfold prodExpect diagState
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 :
      (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (if i = j then s i else 0) * A i k * B j l * (if k = l then s k else 0)) =
      ∑ k : Fin d, ∑ l : Fin d, s i * A i k * B i l * (if k = l then s k else 0) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Ne.symm hlk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

attribute [irreducible] prodExpect stateNormSq

/-! ### Part 1: Sanity Check — Exact Qubit (`d = 2`) Attainment of `1 / 4` -/

private noncomputable def d2A1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 : ℝ) / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, (1 : ℝ) / 4]

private noncomputable def d2A2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 4, Real.sqrt 3 / 4; Real.sqrt 3 / 4, (3 : ℝ) / 4]

private noncomputable def d2A3 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 0, 0]

private noncomputable def d2State : Fin 2 → Fin 2 → ℝ :=
  diagState ![1, 1]

private lemma d2A1_proj : IsRealProjector d2A1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [d2A1]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [d2A1, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private lemma d2A2_proj : IsRealProjector d2A2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [d2A2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [d2A2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

private lemma d2A3_proj : IsRealProjector d2A3 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [d2A3]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [d2A3, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Sanity Check (`d = 2`):** The maximally entangled qubit state `|00⟩ + |11⟩` with
    projectors at angles `(π/6, π/3, 0)` attains `I_{3322} = 1/4` identically. -/
theorem i3322_d2_attains_quarter :
    IsRealProjector d2A1 ∧ IsRealProjector d2A2 ∧ IsRealProjector d2A3 ∧
    0 < stateNormSq d2State ∧
    i3322Value d2A1 d2A2 d2A3 d2A1 d2A2 d2A3 d2State = (1 : ℝ) / 4 := by
  refine ⟨d2A1_proj, d2A2_proj, d2A3_proj, ?_, ?_⟩
  · simp [d2State, stateNormSq_diagState, Fin.sum_univ_two]
  · have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hnorm : stateNormSq d2State = 2 := by
      simp [d2State, stateNormSq_diagState, Fin.sum_univ_two]
      norm_num
    have hexp : i3322Expect d2A1 d2A2 d2A3 d2A1 d2A2 d2A3 d2State = (1 : ℝ) / 2 := by
      unfold i3322Expect
      simp only [d2State, prodExpect_diagState, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, d2A1, d2A2, d2A3]
      norm_num
      nlinarith
    rw [i3322Value, hnorm, hexp]
    norm_num

/-! ### Part 2: General Kernel-`decide` Integer-Scaled Rational Projector Verifier -/

/-- Pure-integer check that `D⁻¹ • M` is a symmetric orthogonal projector (`Mᵀ = M ∧ M² = D·M`). -/
def isScaledProjZ {d : ℕ} (D : ℤ) (M : Matrix (Fin d) (Fin d) ℤ) : Bool :=
  (D != 0) &&
  (List.finRange d).all fun i =>
    (List.finRange d).all fun j =>
      (M j i == M i j) &&
      (((List.finRange d).foldl (fun acc k => acc + M i k * M k j) (0 : ℤ)) == D * M i j)

private lemma foldl_add_eq_sum_int {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    ring

private lemma finRange_foldl_eq_sum_int {d : ℕ} (f : Fin d → ℤ) :
    (List.finRange d).foldl (fun acc k => acc + f k) (0 : ℤ) = ∑ k : Fin d, f k := by
  rw [foldl_add_eq_sum_int, zero_add]
  simpa using (Fin.sum_univ_def f).symm

/-- Real matrix obtained by scaling an integer matrix `M` by `D⁻¹`. -/
noncomputable def scaledIntMatrix {d : ℕ} (D : ℤ) (M : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (M i j : ℝ) / (D : ℝ)

/-- Any integer matrix `M` and nonzero integer denominator `D` passing `isScaledProjZ`
    defines a genuine real orthogonal projector `scaledIntMatrix D M`. -/
theorem isRealProjector_of_scaledInt {d : ℕ} (D : ℤ) (M : Matrix (Fin d) (Fin d) ℤ)
    (h : isScaledProjZ D M = true) :
    IsRealProjector (scaledIntMatrix D M) := by
  simp only [isScaledProjZ, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨hD, hmat⟩
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  constructor
  · ext i j
    have hij := (hmat i (List.mem_finRange i) j (List.mem_finRange j)).1
    simp only [Matrix.transpose_apply, scaledIntMatrix, Matrix.of_apply]
    rw [hij]
  · ext i j
    have hij := (hmat i (List.mem_finRange i) j (List.mem_finRange j)).2
    rw [finRange_foldl_eq_sum_int] at hij
    have hijR : (∑ k : Fin d, (M i k : ℝ) * (M k j : ℝ)) = (D : ℝ) * (M i j : ℝ) := by
      exact_mod_cast hij
    simp only [Matrix.mul_apply, scaledIntMatrix, Matrix.of_apply]
    calc
      ∑ k : Fin d, ((M i k : ℝ) / (D : ℝ)) * ((M k j : ℝ) / (D : ℝ))
        = (∑ k : Fin d, (M i k : ℝ) * (M k j : ℝ)) / ((D : ℝ) * (D : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ((D : ℝ) * (M i j : ℝ)) / ((D : ℝ) * (D : ℝ)) := by rw [hijR]
      _ = (M i j : ℝ) / (D : ℝ) := by field_simp [hDR]

/-! ### Part 3: Algebraic Block-2×2 Rational Projectors & Exact `d = 12` Certificate -/

/-- Rational 2×2 rank-1 orthogonal projector over `ℝ`:
    `P(p, q, sgn) = 1/(p² + q²) * [[p², sgn·pq], [sgn·pq, q²]]`. -/
noncomputable def proj2R (p q sgn : ℤ) (r c : ℕ) : ℝ :=
  let den : ℝ := (p : ℝ) * (p : ℝ) + (q : ℝ) * (q : ℝ)
  match r, c with
  | 0, 0 => ((p : ℝ) * (p : ℝ)) / den
  | 0, 1 => ((sgn : ℝ) * (p : ℝ) * (q : ℝ)) / den
  | 1, 0 => ((sgn : ℝ) * (p : ℝ) * (q : ℝ)) / den
  | 1, 1 => ((q : ℝ) * (q : ℝ)) / den
  | _, _ => 0

private lemma proj2R_symm (p q sgn : ℤ) (r c : ℕ) :
    proj2R p q sgn c r = proj2R p q sgn r c := by
  cases r with
  | zero =>
    cases c with
    | zero => rfl
    | succ c' => cases c' <;> rfl
  | succ r' =>
    cases r' with
    | zero =>
      cases c with
      | zero => rfl
      | succ c' => cases c' <;> rfl
    | succ _ =>
      cases c with
      | zero => rfl
      | succ c' => cases c' <;> rfl

private lemma proj2R_idem (p q sgn : ℤ) (hsgn : sgn * sgn = 1)
    (hden : (p : ℝ) * (p : ℝ) + (q : ℝ) * (q : ℝ) ≠ 0) (r c : ℕ) (hr : r < 2) (hc : c < 2) :
    proj2R p q sgn r 0 * proj2R p q sgn 0 c + proj2R p q sgn r 1 * proj2R p q sgn 1 c =
      proj2R p q sgn r c := by
  have hsgnSq : (sgn : ℝ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hsgn
  have hden' : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by simpa [sq] using hden
  interval_cases r <;> interval_cases c <;>
    simp only [proj2R] <;> field_simp [hden, hden'] <;>
    (try rw [hsgnSq]) <;> ring

/-- Even-bond block-2×2 projector on `Fin 12` (bonds `(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)`). -/
noncomputable def evenBlock12 (pqs : Fin 6 → ℤ × ℤ) (sgn : ℤ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      let pq := pqs ⟨i.val / 2, by omega⟩
      proj2R pq.1 pq.2 sgn (i.val % 2) (j.val % 2)
    else 0

/-- Odd-bond block-2×2 projector on `Fin 12` (bonds `(1,2),(3,4),(5,6),(7,8),(9,10)`
    plus diagonal entries `b0` at index 0 and `b11` at index 11). -/
noncomputable def oddBlock12 (pqs : Fin 5 → ℤ × ℤ) (sgn : ℤ) (b0 b11 : ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then b0
    else if i.val = 11 ∧ j.val = 11 then b11
    else if h : 1 ≤ i.val ∧ i.val ≤ 10 ∧ 1 ≤ j.val ∧ j.val ≤ 10 ∧
        (i.val - 1) / 2 = (j.val - 1) / 2 then
      let pq := pqs ⟨(i.val - 1) / 2, by omega⟩
      proj2R pq.1 pq.2 sgn ((i.val - 1) % 2) ((j.val - 1) % 2)
    else 0

theorem evenBlock12_isRealProjector (pqs : Fin 6 → ℤ × ℤ) (sgn : ℤ)
    (hsgn : sgn * sgn = 1)
    (hden : ∀ b : Fin 6, ((pqs b).1 : ℝ) * ((pqs b).1 : ℝ) + ((pqs b).2 : ℝ) * ((pqs b).2 : ℝ) ≠ 0) :
    IsRealProjector (evenBlock12 pqs sgn) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, evenBlock12, Matrix.of_apply]
    by_cases h : j.val / 2 = i.val / 2
    · have h' : i.val / 2 = j.val / 2 := h.symm
      rw [if_pos h, if_pos h']
      have hfin : (⟨j.val / 2, by omega⟩ : Fin 6) = ⟨i.val / 2, by omega⟩ := Fin.ext h
      rw [hfin]
      exact proj2R_symm _ _ _ _ _
    · have h' : i.val / 2 ≠ j.val / 2 := Ne.symm h
      rw [if_neg h, if_neg h']
  · ext i j
    simp only [Matrix.mul_apply, evenBlock12, Matrix.of_apply]
    set b : Fin 6 := ⟨i.val / 2, by omega⟩
    let k0 : Fin 12 := ⟨2 * b.val, by omega⟩
    let k1 : Fin 12 := ⟨2 * b.val + 1, by omega⟩
    have hne : k0 ≠ k1 := by intro heq; have := congrArg Fin.val heq; dsimp [k0, k1] at this; omega
    have hsubset :
        (∑ k : Fin 12,
          (if i.val / 2 = k.val / 2 then
            proj2R (pqs ⟨i.val / 2, by omega⟩).1 (pqs ⟨i.val / 2, by omega⟩).2 sgn (i.val % 2) (k.val % 2)
           else 0) *
          (if k.val / 2 = j.val / 2 then
            proj2R (pqs ⟨k.val / 2, by omega⟩).1 (pqs ⟨k.val / 2, by omega⟩).2 sgn (k.val % 2) (j.val % 2)
           else 0))
        = ∑ k ∈ ({k0, k1} : Finset (Fin 12)),
          (if i.val / 2 = k.val / 2 then
            proj2R (pqs ⟨i.val / 2, by omega⟩).1 (pqs ⟨i.val / 2, by omega⟩).2 sgn (i.val % 2) (k.val % 2)
           else 0) *
          (if k.val / 2 = j.val / 2 then
            proj2R (pqs ⟨k.val / 2, by omega⟩).1 (pqs ⟨k.val / 2, by omega⟩).2 sgn (k.val % 2) (j.val % 2)
           else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hkne : i.val / 2 ≠ k.val / 2 := by
        intro heq
        apply hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hmod : k.val % 2 = 0
        · left; apply Fin.ext; dsimp [k0, b]; omega
        · right; apply Fin.ext; dsimp [k1, b]; omega
      rw [if_neg hkne, zero_mul]
    rw [hsubset, Finset.sum_pair hne]
    have hk0_div : i.val / 2 = k0.val / 2 := by dsimp [k0, b]; omega
    have hk1_div : i.val / 2 = k1.val / 2 := by dsimp [k1, b]; omega
    have hk0_mod : k0.val % 2 = 0 := by dsimp [k0]; omega
    have hk1_mod : k1.val % 2 = 1 := by dsimp [k1]; omega
    rw [if_pos hk0_div, if_pos hk1_div]
    by_cases hij : i.val / 2 = j.val / 2
    · have h0j : k0.val / 2 = j.val / 2 := hk0_div.symm.trans hij
      have h1j : k1.val / 2 = j.val / 2 := hk1_div.symm.trans hij
      rw [if_pos h0j, if_pos h1j, if_pos hij, hk0_mod, hk1_mod]
      have hf0 : (⟨k0.val / 2, by omega⟩ : Fin 6) = b := Fin.ext hk0_div.symm
      have hf1 : (⟨k1.val / 2, by omega⟩ : Fin 6) = b := Fin.ext hk1_div.symm
      rw [hf0, hf1]
      exact proj2R_idem _ _ _ hsgn (hden b) (i.val % 2) (j.val % 2) (by omega) (by omega)
    · have h0j : k0.val / 2 ≠ j.val / 2 := by rw [← hk0_div]; exact hij
      have h1j : k1.val / 2 ≠ j.val / 2 := by rw [← hk1_div]; exact hij
      rw [if_neg h0j, if_neg h1j, if_neg hij]
      ring

theorem oddBlock12_isRealProjector (pqs : Fin 5 → ℤ × ℤ) (sgn : ℤ) (b0 b11 : ℝ)
    (hsgn : sgn * sgn = 1) (hb0 : b0 * b0 = b0) (hb11 : b11 * b11 = b11)
    (hden : ∀ b : Fin 5, ((pqs b).1 : ℝ) * ((pqs b).1 : ℝ) + ((pqs b).2 : ℝ) * ((pqs b).2 : ℝ) ≠ 0) :
    IsRealProjector (oddBlock12 pqs sgn b0 b11) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, oddBlock12, Matrix.of_apply]
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · have h0' : j.val = 0 ∧ i.val = 0 := ⟨h0.2, h0.1⟩
      rw [if_pos h0', if_pos h0]
    · have h0' : ¬ (j.val = 0 ∧ i.val = 0) := fun h => h0 ⟨h.2, h.1⟩
      rw [if_neg h0', if_neg h0]
      by_cases h11 : i.val = 11 ∧ j.val = 11
      · have h11' : j.val = 11 ∧ i.val = 11 := ⟨h11.2, h11.1⟩
        rw [if_pos h11', if_pos h11]
      · have h11' : ¬ (j.val = 11 ∧ i.val = 11) := fun h => h11 ⟨h.2, h.1⟩
        rw [if_neg h11', if_neg h11]
        by_cases hm : 1 ≤ i.val ∧ i.val ≤ 10 ∧ 1 ≤ j.val ∧ j.val ≤ 10 ∧
            (i.val - 1) / 2 = (j.val - 1) / 2
        · have hm' : 1 ≤ j.val ∧ j.val ≤ 10 ∧ 1 ≤ i.val ∧ i.val ≤ 10 ∧
              (j.val - 1) / 2 = (i.val - 1) / 2 := ⟨hm.2.2.1, hm.2.2.2.1, hm.1, hm.2.1, hm.2.2.2.2.symm⟩
          rw [dif_pos hm', dif_pos hm]
          have hfin : (⟨(j.val - 1) / 2, by omega⟩ : Fin 5) = ⟨(i.val - 1) / 2, by omega⟩ :=
            Fin.ext hm.2.2.2.2.symm
          rw [hfin]
          exact proj2R_symm _ _ _ _ _
        · have hm' : ¬ (1 ≤ j.val ∧ j.val ≤ 10 ∧ 1 ≤ i.val ∧ i.val ≤ 10 ∧
              (j.val - 1) / 2 = (i.val - 1) / 2) := fun h =>
            hm ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
          rw [dif_neg hm', dif_neg hm]
  · ext i j
    simp only [Matrix.mul_apply]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hi_eq
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 12)]
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by decide⟩ := Fin.ext hj0
          subst hj_eq
          simp [oddBlock12, hb0]
        · have hj0' : j ≠ 0 := fun h => hj0 (by simpa using congrArg Fin.val h)
          simp [oddBlock12, hj0']
      · intro k _ hk
        have hk0' : k ≠ 0 := fun h => hk (by simpa using h)
        simp [oddBlock12, hk0']
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hi11 : i.val = 11
      · have hi_eq : i = ⟨11, by decide⟩ := Fin.ext hi11
        subst hi_eq
        rw [Finset.sum_eq_single (⟨11, by decide⟩ : Fin 12)]
        · by_cases hj11 : j.val = 11
          · have hj_eq : j = ⟨11, by decide⟩ := Fin.ext hj11
            subst hj_eq
            simp [oddBlock12, hb11]
          · have hj11' : j ≠ ⟨11, by decide⟩ := fun h => hj11 (congrArg Fin.val h)
            simp [oddBlock12, hj11, hj11']
        · intro k _ hk
          have hk11 : k.val ≠ 11 := fun h => hk (Fin.ext h)
          simp [oddBlock12, hk11]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi_mid : 1 ≤ i.val ∧ i.val ≤ 10 := by omega
        set b : Fin 5 := ⟨(i.val - 1) / 2, by omega⟩
        let k0 : Fin 12 := ⟨2 * b.val + 1, by omega⟩
        let k1 : Fin 12 := ⟨2 * b.val + 2, by omega⟩
        have hne : k0 ≠ k1 := by intro heq; have := congrArg Fin.val heq; dsimp [k0, k1] at this; omega
        have hsub :
            (∑ k : Fin 12, oddBlock12 pqs sgn b0 b11 i k * oddBlock12 pqs sgn b0 b11 k j) =
            ∑ k ∈ ({k0, k1} : Finset (Fin 12)),
              oddBlock12 pqs sgn b0 b11 i k * oddBlock12 pqs sgn b0 b11 k j := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          have hzero : oddBlock12 pqs sgn b0 b11 i k = 0 := by
            simp only [oddBlock12, Matrix.of_apply, hi0, hi11, false_and, ↓reduceIte]
            split_ifs with hc
            · exfalso; apply hk
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hmod : (k.val - 1) % 2 = 0
              · left; apply Fin.ext; dsimp [k0, b]; omega
              · right; apply Fin.ext; dsimp [k1, b]; omega
            · rfl
          rw [hzero, zero_mul]
        rw [hsub, Finset.sum_pair hne]
        by_cases hj_mid : 1 ≤ j.val ∧ j.val ≤ 10 ∧ (i.val - 1) / 2 = (j.val - 1) / 2
        · have hk0_cond : 1 ≤ k0.val ∧ k0.val ≤ 10 := by dsimp [k0, b]; omega
          have hk1_cond : 1 ≤ k1.val ∧ k1.val ≤ 10 := by dsimp [k1, b]; omega
          have hk0_div : (k0.val - 1) / 2 = (i.val - 1) / 2 := by dsimp [k0, b]; omega
          have hk1_div : (k1.val - 1) / 2 = (i.val - 1) / 2 := by dsimp [k1, b]; omega
          have hk0_mod : (k0.val - 1) % 2 = 0 := by dsimp [k0]; omega
          have hk1_mod : (k1.val - 1) % 2 = 1 := by dsimp [k1]; omega
          have hk0_ne0 : k0.val ≠ 0 := by omega
          have hk0_ne11 : k0.val ≠ 11 := by omega
          have hk1_ne0 : k1.val ≠ 0 := by omega
          have hk1_ne11 : k1.val ≠ 11 := by omega
          have hc_ik0 : 1 ≤ i.val ∧ i.val ≤ 10 ∧ 1 ≤ k0.val ∧ k0.val ≤ 10 ∧
              (i.val - 1) / 2 = (k0.val - 1) / 2 := ⟨hi_mid.1, hi_mid.2, hk0_cond.1, hk0_cond.2, hk0_div.symm⟩
          have hc_k0j : 1 ≤ k0.val ∧ k0.val ≤ 10 ∧ 1 ≤ j.val ∧ j.val ≤ 10 ∧
              (k0.val - 1) / 2 = (j.val - 1) / 2 := ⟨hk0_cond.1, hk0_cond.2, hj_mid.1, hj_mid.2.1, hk0_div.trans hj_mid.2.2⟩
          have hc_ik1 : 1 ≤ i.val ∧ i.val ≤ 10 ∧ 1 ≤ k1.val ∧ k1.val ≤ 10 ∧
              (i.val - 1) / 2 = (k1.val - 1) / 2 := ⟨hi_mid.1, hi_mid.2, hk1_cond.1, hk1_cond.2, hk1_div.symm⟩
          have hc_k1j : 1 ≤ k1.val ∧ k1.val ≤ 10 ∧ 1 ≤ j.val ∧ j.val ≤ 10 ∧
              (k1.val - 1) / 2 = (j.val - 1) / 2 := ⟨hk1_cond.1, hk1_cond.2, hj_mid.1, hj_mid.2.1, hk1_div.trans hj_mid.2.2⟩
          have hc_ij : 1 ≤ i.val ∧ i.val ≤ 10 ∧ 1 ≤ j.val ∧ j.val ≤ 10 ∧
              (i.val - 1) / 2 = (j.val - 1) / 2 := ⟨hi_mid.1, hi_mid.2, hj_mid.1, hj_mid.2.1, hj_mid.2.2⟩
          simp only [oddBlock12, Matrix.of_apply, hi0, hi11, hk0_ne0, hk0_ne11, hk1_ne0, hk1_ne11,
            false_and, ↓reduceIte]
          rw [dif_pos hc_ik0, dif_pos hc_k0j, dif_pos hc_ik1, dif_pos hc_k1j, dif_pos hc_ij,
            hk0_mod, hk1_mod]
          have hf0 : (⟨(k0.val - 1) / 2, by omega⟩ : Fin 5) = b := Fin.ext hk0_div
          have hf1 : (⟨(k1.val - 1) / 2, by omega⟩ : Fin 5) = b := Fin.ext hk1_div
          rw [hf0, hf1]
          exact proj2R_idem _ _ _ hsgn (hden b) ((i.val - 1) % 2) ((j.val - 1) % 2)
            (by omega) (by omega)
        · have hz0 : oddBlock12 pqs sgn b0 b11 k0 j = 0 := by
            simp only [oddBlock12, Matrix.of_apply]
            have hk0_ne0 : k0.val ≠ 0 := by dsimp [k0]; omega
            have hk0_ne11 : k0.val ≠ 11 := by dsimp [k0, b]; omega
            have hk0_div : (k0.val - 1) / 2 = (i.val - 1) / 2 := by dsimp [k0, b]; omega
            simp only [hk0_ne0, hk0_ne11, false_and, ↓reduceIte]
            split_ifs with hc
            · exact False.elim (hj_mid ⟨hc.2.2.1, hc.2.2.2.1, hk0_div.symm.trans hc.2.2.2.2⟩)
            · rfl
          have hz1 : oddBlock12 pqs sgn b0 b11 k1 j = 0 := by
            simp only [oddBlock12, Matrix.of_apply]
            have hk1_ne0 : k1.val ≠ 0 := by dsimp [k1]; omega
            have hk1_ne11 : k1.val ≠ 11 := by dsimp [k1, b]; omega
            have hk1_div : (k1.val - 1) / 2 = (i.val - 1) / 2 := by dsimp [k1, b]; omega
            simp only [hk1_ne0, hk1_ne11, false_and, ↓reduceIte]
            split_ifs with hc
            · exact False.elim (hj_mid ⟨hc.2.2.1, hc.2.2.2.1, hk1_div.symm.trans hc.2.2.2.2⟩)
            · rfl
          have hzij : oddBlock12 pqs sgn b0 b11 i j = 0 := by
            simp only [oddBlock12, Matrix.of_apply, hi0, hi11, false_and, ↓reduceIte]
            split_ifs with hc
            · exact False.elim (hj_mid ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)
            · rfl
          rw [hz0, hz1, hzij]; ring

/-! ### Explicit `d = 12` Rational Strategy Beating `1 / 4 + 6.35 × 10⁻⁵` -/

def evenPQs12 : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (19, 9)
  | ⟨1, _⟩ => (23, 6)
  | ⟨2, _⟩ => (4, 1)
  | ⟨3, _⟩ => (33, 8)
  | ⟨4, _⟩ => (13, 3)
  | ⟨5, _⟩ => (31, 6)

def oddPQs12 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (45, 149)
  | ⟨1, _⟩ => (34, 135)
  | ⟨2, _⟩ => (44, 179)
  | ⟨3, _⟩ => (49, 206)
  | ⟨4, _⟩ => (52, 237)

def halfEven12 : Fin 6 → ℤ × ℤ := fun _ => (1, 1)
def halfOdd12 : Fin 5 → ℤ × ℤ := fun _ => (1, 1)

noncomputable def d12A1 : Matrix (Fin 12) (Fin 12) ℝ := evenBlock12 evenPQs12 1
noncomputable def d12A2 : Matrix (Fin 12) (Fin 12) ℝ := evenBlock12 evenPQs12 (-1)
noncomputable def d12A3 : Matrix (Fin 12) (Fin 12) ℝ := oddBlock12 halfOdd12 1 0 0
noncomputable def d12B1 : Matrix (Fin 12) (Fin 12) ℝ := oddBlock12 oddPQs12 1 0 0
noncomputable def d12B2 : Matrix (Fin 12) (Fin 12) ℝ := oddBlock12 oddPQs12 (-1) 1 0
noncomputable def d12B3 : Matrix (Fin 12) (Fin 12) ℝ := evenBlock12 halfEven12 1

def d12StateVec : Fin 12 → ℝ
  | ⟨0, _⟩ => 356
  | ⟨1, _⟩ => 399
  | ⟨2, _⟩ => 400
  | ⟨3, _⟩ => 372
  | ⟨4, _⟩ => 338
  | ⟨5, _⟩ => 304
  | ⟨6, _⟩ => 268
  | ⟨7, _⟩ => 232
  | ⟨8, _⟩ => 196
  | ⟨9, _⟩ => 159
  | ⟨10, _⟩ => 120
  | ⟨11, _⟩ => 78

noncomputable def d12State : Fin 12 → Fin 12 → ℝ := diagState d12StateVec

lemma d12A1_proj : IsRealProjector d12A1 :=
  evenBlock12_isRealProjector evenPQs12 1 (by norm_num)
    (fun b => by fin_cases b <;> norm_num [evenPQs12])

lemma d12A2_proj : IsRealProjector d12A2 :=
  evenBlock12_isRealProjector evenPQs12 (-1) (by norm_num)
    (fun b => by fin_cases b <;> norm_num [evenPQs12])

lemma d12A3_proj : IsRealProjector d12A3 :=
  oddBlock12_isRealProjector halfOdd12 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun b => by fin_cases b <;> norm_num [halfOdd12])

lemma d12B1_proj : IsRealProjector d12B1 :=
  oddBlock12_isRealProjector oddPQs12 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (fun b => by fin_cases b <;> norm_num [oddPQs12])

lemma d12B2_proj : IsRealProjector d12B2 :=
  oddBlock12_isRealProjector oddPQs12 (-1) 1 0 (by norm_num) (by norm_num) (by norm_num)
    (fun b => by fin_cases b <;> norm_num [oddPQs12])

lemma d12B3_proj : IsRealProjector d12B3 :=
  evenBlock12_isRealProjector halfEven12 1 (by norm_num)
    (fun b => by fin_cases b <;> norm_num [halfEven12])

/-- Diagonal site contribution to `i3322Expect` at site `i`. -/
private noncomputable def diagTerm12 (i : Fin 12) : ℝ :=
  d12StateVec i * d12StateVec i *
    (- d12A1 i i - 2 * d12B1 i i - d12B2 i i
     + (d12A1 i i + d12A2 i i) * (d12B1 i i + d12B2 i i)
     + (d12A1 i i - d12A2 i i) * d12B3 i i
     + d12A3 i i * (d12B1 i i - d12B2 i i))

/-- Even-bond `(2b, 2b+1)` off-diagonal contribution to `i3322Expect`. -/
private noncomputable def evenBondTerm12 (b : Fin 6) : ℝ :=
  2 * d12StateVec ⟨2 * b.val, by omega⟩ * d12StateVec ⟨2 * b.val + 1, by omega⟩ *
    (d12A1 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ -
     d12A2 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩) *
    d12B3 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩

/-- Odd-bond `(2b+1, 2b+2)` off-diagonal contribution to `i3322Expect`. -/
private noncomputable def oddBondTerm12 (b : Fin 5) : ℝ :=
  2 * d12StateVec ⟨2 * b.val + 1, by omega⟩ * d12StateVec ⟨2 * b.val + 2, by omega⟩ *
    d12A3 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩ *
    (d12B1 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩ -
     d12B2 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩)

private lemma sum_fin12_pairs (f : Fin 12 → ℝ) :
    (∑ i : Fin 12, f i) =
      ∑ b : Fin 6, (f ⟨2 * b.val, by omega⟩ + f ⟨2 * b.val + 1, by omega⟩) := by
  rw [Fin.sum_univ_def, Fin.sum_univ_def]
  change
    f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ + 0))))))))))) =
    (f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + ((f ⟨2, by decide⟩ + f ⟨3, by decide⟩) +
    ((f ⟨4, by decide⟩ + f ⟨5, by decide⟩) + ((f ⟨6, by decide⟩ + f ⟨7, by decide⟩) +
    ((f ⟨8, by decide⟩ + f ⟨9, by decide⟩) + ((f ⟨10, by decide⟩ + f ⟨11, by decide⟩) + 0)))))
  ring

private lemma sum_fin12_odd_pairs (f : Fin 12 → ℝ) (h0 : f ⟨0, by decide⟩ = 0)
    (h11 : f ⟨11, by decide⟩ = 0) :
    (∑ i : Fin 12, f i) =
      ∑ b : Fin 5, (f ⟨2 * b.val + 1, by omega⟩ + f ⟨2 * b.val + 2, by omega⟩) := by
  rw [Fin.sum_univ_def, Fin.sum_univ_def]
  change
    f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
    (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ +
    (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ + (f ⟨11, by decide⟩ + 0))))))))))) =
    (f ⟨1, by decide⟩ + f ⟨2, by decide⟩) + ((f ⟨3, by decide⟩ + f ⟨4, by decide⟩) +
    ((f ⟨5, by decide⟩ + f ⟨6, by decide⟩) + ((f ⟨7, by decide⟩ + f ⟨8, by decide⟩) +
    ((f ⟨9, by decide⟩ + f ⟨10, by decide⟩) + 0))))
  rw [h0, h11]
  ring

private lemma even_offdiag_collapse :
    (∑ i : Fin 12, ∑ k : Fin 12,
      if i ≠ k then
        d12StateVec i * d12StateVec k * ((d12A1 i k - d12A2 i k) * d12B3 i k)
      else 0)
    = ∑ b : Fin 6, evenBondTerm12 b := by
  have hinner : ∀ i : Fin 12,
      (∑ k : Fin 12,
        if i ≠ k then
          d12StateVec i * d12StateVec k * ((d12A1 i k - d12A2 i k) * d12B3 i k)
        else 0)
      = d12StateVec i * d12StateVec ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ *
          ((d12A1 i ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ -
            d12A2 i ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩) *
           d12B3 i ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩) := by
    intro i
    let p : Fin 12 := ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩
    have hne : i ≠ p := by intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
    rw [Finset.sum_eq_single p]
    · exact if_pos hne
    · intro k _ hkp
      by_cases hik : i = k
      · simp [hik]
      · have hdiv : i.val / 2 ≠ k.val / 2 := by
          intro hdiv
          apply hkp
          apply Fin.ext
          dsimp [p]
          have hmod : i.val % 2 ≠ k.val % 2 := by intro hm; apply hik; apply Fin.ext; omega
          omega
        simp [hik, d12B3, evenBlock12, hdiv]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hinner]
  rw [sum_fin12_pairs]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := b.isLt
  have hf1 : (⟨2 * (2 * b.val / 2) + (1 - 2 * b.val % 2), by omega⟩ : Fin 12) =
      ⟨2 * b.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hf2 : (⟨2 * ((2 * b.val + 1) / 2) + (1 - (2 * b.val + 1) % 2), by omega⟩ : Fin 12) =
      ⟨2 * b.val, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hf1, hf2]
  have hA1s : d12A1 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ =
      d12A1 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ := by
    have := congrFun (congrFun d12A1_proj.1 ⟨2 * b.val, by omega⟩) ⟨2 * b.val + 1, by omega⟩
    simpa [Matrix.transpose_apply] using this
  have hA2s : d12A2 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ =
      d12A2 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ := by
    have := congrFun (congrFun d12A2_proj.1 ⟨2 * b.val, by omega⟩) ⟨2 * b.val + 1, by omega⟩
    simpa [Matrix.transpose_apply] using this
  have hB3s : d12B3 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ =
      d12B3 ⟨2 * b.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ := by
    have := congrFun (congrFun d12B3_proj.1 ⟨2 * b.val, by omega⟩) ⟨2 * b.val + 1, by omega⟩
    simpa [Matrix.transpose_apply] using this
  rw [hA1s, hA2s, hB3s]
  unfold evenBondTerm12
  ring

private lemma odd_offdiag_collapse :
    (∑ i : Fin 12, ∑ k : Fin 12,
      if i ≠ k then
        d12StateVec i * d12StateVec k * (d12A3 i k * (d12B1 i k - d12B2 i k))
      else 0)
    = ∑ b : Fin 5, oddBondTerm12 b := by
  have hinner0 :
      (∑ k : Fin 12,
        if (⟨0, by decide⟩ : Fin 12) ≠ k then
          d12StateVec ⟨0, by decide⟩ * d12StateVec k *
            (d12A3 ⟨0, by decide⟩ k * (d12B1 ⟨0, by decide⟩ k - d12B2 ⟨0, by decide⟩ k))
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h
    · simp [d12A3, oddBlock12]
    · rfl
  have hinner11 :
      (∑ k : Fin 12,
        if (⟨11, by decide⟩ : Fin 12) ≠ k then
          d12StateVec ⟨11, by decide⟩ * d12StateVec k *
            (d12A3 ⟨11, by decide⟩ k * (d12B1 ⟨11, by decide⟩ k - d12B2 ⟨11, by decide⟩ k))
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h
    · simp [d12A3, oddBlock12]
    · rfl
  have hinner_mid : ∀ i : Fin 12, (hi1 : 1 ≤ i.val) → (hi10 : i.val ≤ 10) →
      (∑ k : Fin 12,
        if i ≠ k then
          d12StateVec i * d12StateVec k * (d12A3 i k * (d12B1 i k - d12B2 i k))
        else 0)
      = d12StateVec i * d12StateVec ⟨2 * ((i.val - 1) / 2) + 1 + (1 - (i.val - 1) % 2), by omega⟩ *
          (d12A3 i ⟨2 * ((i.val - 1) / 2) + 1 + (1 - (i.val - 1) % 2), by omega⟩ *
           (d12B1 i ⟨2 * ((i.val - 1) / 2) + 1 + (1 - (i.val - 1) % 2), by omega⟩ -
            d12B2 i ⟨2 * ((i.val - 1) / 2) + 1 + (1 - (i.val - 1) % 2), by omega⟩)) := by
    intro i hi1 hi10
    let p : Fin 12 := ⟨2 * ((i.val - 1) / 2) + 1 + (1 - (i.val - 1) % 2), by omega⟩
    have hne : i ≠ p := by intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
    rw [Finset.sum_eq_single p]
    · exact if_pos hne
    · intro k _ hkp
      by_cases hik : i = k
      · simp [hik]
      · have hzero : d12A3 i k = 0 := by
          simp only [d12A3, oddBlock12, Matrix.of_apply]
          have hi0 : i.val ≠ 0 := by omega
          have hi11 : i.val ≠ 11 := by omega
          simp only [hi0, hi11, false_and, ↓reduceIte]
          split_ifs with hc
          · exfalso; apply hkp; apply Fin.ext; dsimp [p]
            have hmod : (i.val - 1) % 2 ≠ (k.val - 1) % 2 := by
              intro hm; apply hik; apply Fin.ext; omega
            omega
          · rfl
        simp [hik, hzero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [sum_fin12_odd_pairs _ hinner0 hinner11]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := b.isLt
  rw [hinner_mid ⟨2 * b.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hinner_mid ⟨2 * b.val + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have hf1 : (⟨2 * ((2 * b.val + 1 - 1) / 2) + 1 + (1 - (2 * b.val + 1 - 1) % 2), by omega⟩ : Fin 12) =
      ⟨2 * b.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hf2 : (⟨2 * ((2 * b.val + 2 - 1) / 2) + 1 + (1 - (2 * b.val + 2 - 1) % 2), by omega⟩ : Fin 12) =
      ⟨2 * b.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hf1, hf2]
  have hA3s : d12A3 ⟨2 * b.val + 2, by omega⟩ ⟨2 * b.val + 1, by omega⟩ =
      d12A3 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩ := by
    have := congrFun (congrFun d12A3_proj.1 ⟨2 * b.val + 1, by omega⟩) ⟨2 * b.val + 2, by omega⟩
    simpa [Matrix.transpose_apply] using this
  have hB1s : d12B1 ⟨2 * b.val + 2, by omega⟩ ⟨2 * b.val + 1, by omega⟩ =
      d12B1 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩ := by
    have := congrFun (congrFun d12B1_proj.1 ⟨2 * b.val + 1, by omega⟩) ⟨2 * b.val + 2, by omega⟩
    simpa [Matrix.transpose_apply] using this
  have hB2s : d12B2 ⟨2 * b.val + 2, by omega⟩ ⟨2 * b.val + 1, by omega⟩ =
      d12B2 ⟨2 * b.val + 1, by omega⟩ ⟨2 * b.val + 2, by omega⟩ := by
    have := congrFun (congrFun d12B2_proj.1 ⟨2 * b.val + 1, by omega⟩) ⟨2 * b.val + 2, by omega⟩
    simpa [Matrix.transpose_apply] using this
  rw [hA3s, hB1s, hB2s]
  unfold oddBondTerm12
  ring

private lemma d12_expect_eq :
    i3322Expect d12A1 d12A2 d12A3 d12B1 d12B2 d12B3 d12State =
      (∑ i : Fin 12, diagTerm12 i) +
      (∑ b : Fin 6, evenBondTerm12 b) +
      (∑ b : Fin 5, oddBondTerm12 b) := by
  unfold i3322Expect d12State
  simp only [prodExpect_diagState]
  have hterm : ∀ i k : Fin 12,
      (if i = k then d12StateVec i * d12StateVec i * (- d12A1 i i - 2 * d12B1 i i - d12B2 i i) else 0) +
      d12StateVec i * d12StateVec k *
        ((d12A1 i k + d12A2 i k) * (d12B1 i k + d12B2 i k) +
         (d12A1 i k - d12A2 i k) * d12B3 i k +
         d12A3 i k * (d12B1 i k - d12B2 i k))
      =
      - (d12StateVec i * d12A1 i k * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12StateVec k)
      - 2 * (d12StateVec i * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12B1 i k * d12StateVec k)
      - (d12StateVec i * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12B2 i k * d12StateVec k)
      + (d12StateVec i * d12A1 i k * d12B1 i k * d12StateVec k)
      + (d12StateVec i * d12A1 i k * d12B2 i k * d12StateVec k)
      + (d12StateVec i * d12A1 i k * d12B3 i k * d12StateVec k)
      + (d12StateVec i * d12A2 i k * d12B1 i k * d12StateVec k)
      + (d12StateVec i * d12A2 i k * d12B2 i k * d12StateVec k)
      - (d12StateVec i * d12A2 i k * d12B3 i k * d12StateVec k)
      + (d12StateVec i * d12A3 i k * d12B1 i k * d12StateVec k)
      - (d12StateVec i * d12A3 i k * d12B2 i k * d12StateVec k) := by
    intro i k
    by_cases h : i = k
    · subst h; simp; ring
    · simp [h]; ring
  have hcomb :
      - (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A1 i k * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12StateVec k)
      - 2 * (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12B1 i k * d12StateVec k)
      - (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * (1 : Matrix (Fin 12) (Fin 12) ℝ) i k * d12B2 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A1 i k * d12B1 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A1 i k * d12B2 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A1 i k * d12B3 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A2 i k * d12B1 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A2 i k * d12B2 i k * d12StateVec k)
      - (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A2 i k * d12B3 i k * d12StateVec k)
      + (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A3 i k * d12B1 i k * d12StateVec k)
      - (∑ i : Fin 12, ∑ k : Fin 12, d12StateVec i * d12A3 i k * d12B2 i k * d12StateVec k)
      = ∑ i : Fin 12, ∑ k : Fin 12,
          ((if i = k then d12StateVec i * d12StateVec i * (- d12A1 i i - 2 * d12B1 i i - d12B2 i i) else 0) +
           d12StateVec i * d12StateVec k *
             ((d12A1 i k + d12A2 i k) * (d12B1 i k + d12B2 i k) +
              (d12A1 i k - d12A2 i k) * d12B3 i k +
              d12A3 i k * (d12B1 i k - d12B2 i k))) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hterm i k]
  rw [hcomb]
  have hoff_zero : ∀ i k : Fin 12, i ≠ k →
      (d12A1 i k + d12A2 i k) * (d12B1 i k + d12B2 i k) = 0 := by
    intro i k hne
    have hA : d12A1 i k + d12A2 i k = 0 := by
      simp only [d12A1, d12A2, evenBlock12, Matrix.of_apply]
      split_ifs with hdiv
      · have hmod : i.val % 2 ≠ k.val % 2 := by intro hm; apply hne; apply Fin.ext; omega
        have h1 : i.val % 2 < 2 := by omega
        have h2 : k.val % 2 < 2 := by omega
        interval_cases (i.val % 2) <;> interval_cases (k.val % 2)
        · exact absurd rfl hmod
        · simp [proj2R]; ring
        · simp [proj2R]; ring
        · exact absurd rfl hmod
      · ring
    rw [hA, zero_mul]
  have hsplit_inner : ∀ i : Fin 12,
      (∑ k : Fin 12,
        ((if i = k then d12StateVec i * d12StateVec i * (- d12A1 i i - 2 * d12B1 i i - d12B2 i i) else 0) +
         d12StateVec i * d12StateVec k *
           ((d12A1 i k + d12A2 i k) * (d12B1 i k + d12B2 i k) +
            (d12A1 i k - d12A2 i k) * d12B3 i k +
            d12A3 i k * (d12B1 i k - d12B2 i k))))
      = diagTerm12 i +
        (∑ k : Fin 12, if i ≠ k then d12StateVec i * d12StateVec k * ((d12A1 i k - d12A2 i k) * d12B3 i k) else 0) +
        (∑ k : Fin 12, if i ≠ k then d12StateVec i * d12StateVec k * (d12A3 i k * (d12B1 i k - d12B2 i k)) else 0) := by
    intro i
    have hdiag : diagTerm12 i = ∑ k : Fin 12, if i = k then diagTerm12 i else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : i = k
    · subst h; unfold diagTerm12; simp; ring
    · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, hoff_zero i k h]
      ring
  simp_rw [hsplit_inner, Finset.sum_add_distrib]
  rw [even_offdiag_collapse, odd_offdiag_collapse]

private noncomputable def diagLo12 : Fin 12 → ℝ
  | ⟨0, _⟩ => (-23225376 : ℝ) / 1000
  | ⟨1, _⟩ => (-59342014 : ℝ) / 1000
  | ⟨2, _⟩ => (-40549522 : ℝ) / 1000
  | ⟨3, _⟩ => (-31475874 : ℝ) / 1000
  | ⟨4, _⟩ => (-25371567 : ℝ) / 1000
  | ⟨5, _⟩ => (-19994729 : ℝ) / 1000
  | ⟨6, _⟩ => (-15144138 : ℝ) / 1000
  | ⟨7, _⟩ => (-10994434 : ℝ) / 1000
  | ⟨8, _⟩ => (-7468251 : ℝ) / 1000
  | ⟨9, _⟩ => (-4526837 : ℝ) / 1000
  | ⟨10, _⟩ => (-2125737 : ℝ) / 1000
  | ⟨11, _⟩ => (-219684 : ℝ) / 1000

private noncomputable def evenLo12 : Fin 6 → ℝ
  | ⟨0, _⟩ => (109907348 : ℝ) / 1000
  | ⟨1, _⟩ => (72688141 : ℝ) / 1000
  | ⟨2, _⟩ => (48353882 : ℝ) / 1000
  | ⟨3, _⟩ => (28472617 : ℝ) / 1000
  | ⟨4, _⟩ => (13656134 : ℝ) / 1000
  | ⟨5, _⟩ => (3492397 : ℝ) / 1000

private noncomputable def oddLo12 : Fin 5 → ℝ
  | ⟨0, _⟩ => (88344588 : ℝ) / 1000
  | ⟨1, _⟩ => (59556084 : ℝ) / 1000
  | ⟨2, _⟩ => (37771049 : ℝ) / 1000
  | ⟨3, _⟩ => (20473910 : ℝ) / 1000
  | ⟨4, _⟩ => (7988107 : ℝ) / 1000

private lemma diagTerm12_ge (i : Fin 12) : diagLo12 i ≤ diagTerm12 i := by
  fin_cases i <;>
    simp only [diagLo12, diagTerm12, d12A1, d12A2, d12A3, d12B1, d12B2, d12B3,
      evenBlock12, oddBlock12, Matrix.of_apply, evenPQs12, oddPQs12, halfEven12, halfOdd12,
      proj2R, d12StateVec] <;>
    norm_num

private lemma evenBondTerm12_ge (b : Fin 6) : evenLo12 b ≤ evenBondTerm12 b := by
  fin_cases b <;>
    simp only [evenLo12, evenBondTerm12, d12A1, d12A2, d12B3,
      evenBlock12, Matrix.of_apply, evenPQs12, halfEven12, proj2R, d12StateVec] <;>
    norm_num

private lemma oddBondTerm12_ge (b : Fin 5) : oddLo12 b ≤ oddBondTerm12 b := by
  fin_cases b <;>
    simp only [oddLo12, oddBondTerm12, d12A3, d12B1, d12B2,
      oddBlock12, Matrix.of_apply, oddPQs12, halfOdd12, proj2R, d12StateVec] <;>
    norm_num

/-- **Theorem (`d = 12` Exact Rational $I_{3322}$ Lower Bound):**
    In local dimension `d = 12`, there exist 6 real orthogonal projectors
    `A₁, A₂, A₃, B₁, B₂, B₃ ∈ ℝ^{12×12}` and a nonzero bipartite state `ψ ∈ ℝ^{12} ⊗ ℝ^{12}`
    strictly achieving `I_{3322} > 1/4 + 635 / 10^7 = 0.2500635 > 1/4`. -/
theorem i3322_d12_gt_sharp :
    IsRealProjector d12A1 ∧ IsRealProjector d12A2 ∧ IsRealProjector d12A3 ∧
    IsRealProjector d12B1 ∧ IsRealProjector d12B2 ∧ IsRealProjector d12B3 ∧
    0 < stateNormSq d12State ∧
    ((1 : ℝ) / 4 + (635 : ℝ) / (10 : ℝ) ^ 7) <
      i3322Value d12A1 d12A2 d12A3 d12B1 d12B2 d12B3 d12State := by
  have hnorm : stateNormSq d12State = (1000 : ℝ) * 1000 + 810 := by
    rw [d12State, stateNormSq_diagState]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, d12StateVec]
    norm_num
  refine ⟨d12A1_proj, d12A2_proj, d12A3_proj, d12B1_proj, d12B2_proj, d12B3_proj, ?_, ?_⟩
  · rw [hnorm]; norm_num
  · have hdiag : (∑ i : Fin 12, diagLo12 i) ≤ ∑ i : Fin 12, diagTerm12 i :=
      Finset.sum_le_sum fun i _ => diagTerm12_ge i
    have heven : (∑ b : Fin 6, evenLo12 b) ≤ ∑ b : Fin 6, evenBondTerm12 b :=
      Finset.sum_le_sum fun b _ => evenBondTerm12_ge b
    have hodd : (∑ b : Fin 5, oddLo12 b) ≤ ∑ b : Fin 5, oddBondTerm12 b :=
      Finset.sum_le_sum fun b _ => oddBondTerm12_ge b
    have hsum_lo :
        ((1 : ℝ) / 4 + (635 : ℝ) / (10 : ℝ) ^ 7) * ((1000 : ℝ) * 1000 + 810) <
          (∑ i : Fin 12, diagLo12 i) + (∑ b : Fin 6, evenLo12 b) + (∑ b : Fin 5, oddLo12 b) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, diagLo12, evenLo12, oddLo12]
      norm_num
    have hexp :
        ((1 : ℝ) / 4 + (635 : ℝ) / (10 : ℝ) ^ 7) * ((1000 : ℝ) * 1000 + 810) <
          i3322Expect d12A1 d12A2 d12A3 d12B1 d12B2 d12B3 d12State := by
      rw [d12_expect_eq]
      linarith
    have hpos : (0 : ℝ) < (1000 : ℝ) * 1000 + 810 := by norm_num
    rw [i3322Value, hnorm]
    exact (lt_div_iff₀ hpos).mpr hexp

/-- Corollary: `d = 12` strictly beats the qubit/qutrit/ququart ceiling `1 / 4`. -/
theorem i3322_d12_gt_quarter :
    (1 : ℝ) / 4 < i3322Value d12A1 d12A2 d12A3 d12B1 d12B2 d12B3 d12State := by
  have h := i3322_d12_gt_sharp.2.2.2.2.2.2.2
  have hpos : (0 : ℝ) < (635 : ℝ) / (10 : ℝ) ^ 7 := by norm_num
  linarith

end KS31.I3322
