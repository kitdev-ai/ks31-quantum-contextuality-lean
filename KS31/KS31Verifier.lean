import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import KS31.AlgebraicRings

/-!
# Sound, Kernel-Checked 3D Kochen–Specker Verifier

This module defines:
1. `KSGraph n`: an orthogonality graph with edges and orthogonal triads on `n` rays.
2. `Is010Coloring` / `Is010Colorable`: standard 010-colorability (KS valuation).
3. `RefutationTree n` and computable `verifyRefutation`: a unit-propagating DPLL proof-tree
   checker verified by Lean's kernel (`decide`, NEVER `native_decide`), together with the
   master soundness theorem `verifyRefutation_sound`.
4. Exact geometric definitions `IsKSSetReal` (in `ℝ³`) and `IsKSSetComplex` (in `ℂ³`),
   and master bridge theorems `isKSSetReal_of_cert` and `isKSSetComplex_of_cert` lifting
   computable algebraic certificates over any ring `R` with an injective homomorphism into
   `ℝ` or `ℂ` directly into genuine Kochen–Specker theorems in `ℝ³` / `ℂ³`.
-/

namespace KS31

/-- A 3D orthogonality graph specification on `n` rays. -/
structure KSGraph (n : ℕ) where
  edges : List (Fin n × Fin n)
  triangles : List (Fin n × Fin n × Fin n)

/-- A valid 010-coloring (KS noncontextual valuation) on an orthogonality graph `G`:
    no two orthogonal rays are both `true`, and every orthogonal triad contains a `true`. -/
def Is010Coloring {n : ℕ} (G : KSGraph n) (c : Fin n → Bool) : Prop :=
  (∀ e ∈ G.edges, ¬ (c e.1 = true ∧ c e.2 = true)) ∧
  (∀ t ∈ G.triangles, c t.1 = true ∨ c t.2.1 = true ∨ c t.2.2 = true)

def Is010Colorable {n : ℕ} (G : KSGraph n) : Prop :=
  ∃ c : Fin n → Bool, Is010Coloring G c

/-! ### Unit-Propagating Refutation Tree & Kernel-Checked Soundness -/

/-- Partial assignment of truth values to `Fin n`. -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

/-- A certified DPLL / unit-propagation refutation tree proving 010-uncolorability. -/
inductive RefutationTree (n : ℕ) where
  /-- Edge conflict: both endpoints are assigned `true`. -/
  | conflictEdge (u v : Fin n)
  /-- Triangle conflict: all three vertices of a triangle are assigned `false`. -/
  | conflictTri (a b c : Fin n)
  /-- Unit propagation along an edge `{u, v}`: `u = true` forces `v = false`. -/
  | propEdge (u v : Fin n) (next : RefutationTree n)
  /-- Unit propagation along a triangle `{a, b, c}`: `a = false ∧ b = false` forces `c = true`. -/
  | propTri (a b c : Fin n) (next : RefutationTree n)
  /-- Case split on vertex `v`: both `v = true` and `v = false` lead to refutations. -/
  | branch (v : Fin n) (ifTrue : RefutationTree n) (ifFalse : RefutationTree n)
  deriving Repr

/-- Decidable check that `{u, v}` is an undirected edge in `G.edges`. -/
def hasEdge {n : ℕ} (G : KSGraph n) (u v : Fin n) : Bool :=
  G.edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Decidable check that `{a, b, c}` is a triangle (in any permutation) in `G.triangles`. -/
def hasTri {n : ℕ} (G : KSGraph n) (a b c : Fin n) : Bool :=
  G.triangles.any fun t =>
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    (x == a && ((y == b && z == c) || (y == c && z == b))) ||
    (x == b && ((y == a && z == c) || (y == c && z == a))) ||
    (x == c && ((y == a && z == b) || (y == b && z == a)))

lemma hasEdge_sound {n : ℕ} {G : KSGraph n} {u v : Fin n} {c : Fin n → Bool}
    (hc : Is010Coloring G c) (he : hasEdge G u v = true) :
    ¬ (c u = true ∧ c v = true) := by
  unfold hasEdge at he
  rw [List.any_eq_true] at he
  rcases he with ⟨e, hmem, hmatch⟩
  have hedge := hc.1 e hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hedge
  · intro ⟨h1, h2⟩; exact hedge ⟨h2, h1⟩

lemma hasTri_sound {n : ℕ} {G : KSGraph n} {a b c' : Fin n} {col : Fin n → Bool}
    (hc : Is010Coloring G col) (ht : hasTri G a b c' = true) :
    col a = true ∨ col b = true ∨ col c' = true := by
  unfold hasTri at ht
  rw [List.any_eq_true] at ht
  rcases ht with ⟨t, hmem, hmatch⟩
  have htri := hc.2 t hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with (⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩) |
      ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ <;>
    subst h1 <;> subst h2 <;> subst h3 <;> tauto

/-- Total computable checker verifying that `pf` refutes `G` under partial assignment `ρ`. -/
def verifyRefutation {n : ℕ} (G : KSGraph n) (ρ : PartialAssign n) : RefutationTree n → Bool
  | .conflictEdge u v =>
      hasEdge G u v && (ρ u == some true) && (ρ v == some true)
  | .conflictTri a b c =>
      hasTri G a b c && (ρ a == some false) && (ρ b == some false) && (ρ c == some false)
  | .propEdge u v next =>
      hasEdge G u v && (ρ u == some true) &&
      verifyRefutation G (Function.update ρ v (some false)) next
  | .propTri a b c next =>
      hasTri G a b c && (ρ a == some false) && (ρ b == some false) &&
      verifyRefutation G (Function.update ρ c (some true)) next
  | .branch v ifTrue ifFalse =>
      verifyRefutation G (Function.update ρ v (some true)) ifTrue &&
      verifyRefutation G (Function.update ρ v (some false)) ifFalse

/-- Master soundness theorem for `verifyRefutation`: if it returns `true`, then NO valid
    010-coloring of `G` extends `ρ`. Proven once by structural induction, zero `sorry`. -/
theorem verifyRefutation_sound {n : ℕ} (G : KSGraph n) (ρ : PartialAssign n)
    (pf : RefutationTree n) (hcheck : verifyRefutation G ρ pf = true) :
    ∀ col : Fin n → Bool, Is010Coloring G col → (∀ i b, ρ i = some b → col i = b) → False := by
  induction pf generalizing ρ with
  | conflictEdge u v =>
    intro col hcol hext
    simp only [verifyRefutation, Bool.and_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨he, hu⟩, hv⟩
    exact hasEdge_sound hcol he ⟨hext u true hu, hext v true hv⟩
  | conflictTri a b c =>
    intro col hcol hext
    simp only [verifyRefutation, Bool.and_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨ht, ha⟩, hb⟩, hc⟩
    have hdisj := hasTri_sound hcol ht
    have hca := hext a false ha
    have hcb := hext b false hb
    have hcc := hext c false hc
    rw [hca, hcb, hcc] at hdisj
    simp at hdisj
  | propEdge u v next ih =>
    intro col hcol hext
    simp only [verifyRefutation, Bool.and_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨he, hu⟩, hnext⟩
    have hcu : col u = true := hext u true hu
    have hcv : col v = false := by
      cases h : col v
      · rfl
      · exact False.elim (hasEdge_sound hcol he ⟨hcu, h⟩)
    refine ih (Function.update ρ v (some false)) hnext col hcol ?_
    intro i b hi
    by_cases hiv : i = v
    · subst hiv
      simp only [Function.update_self, Option.some.injEq] at hi
      rw [← hi, hcv]
    · rw [Function.update_of_ne hiv] at hi
      exact hext i b hi
  | propTri a b c next ih =>
    intro col hcol hext
    simp only [verifyRefutation, Bool.and_eq_true, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨ht, ha⟩, hb⟩, hnext⟩
    have hca : col a = false := hext a false ha
    have hcb : col b = false := hext b false hb
    have hcc : col c = true := by
      have hdisj := hasTri_sound hcol ht
      rw [hca, hcb] at hdisj
      simpa using hdisj
    refine ih (Function.update ρ c (some true)) hnext col hcol ?_
    intro i b hi
    by_cases hic : i = c
    · subst hic
      simp only [Function.update_self, Option.some.injEq] at hi
      rw [← hi, hcc]
    · rw [Function.update_of_ne hic] at hi
      exact hext i b hi
  | branch v ifTrue ifFalse ihT ihF =>
    intro col hcol hext
    simp only [verifyRefutation, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hT, hF⟩
    cases hv : col v
    · refine ihF (Function.update ρ v (some false)) hF col hcol ?_
      intro i b hi
      by_cases hiv : i = v
      · subst hiv
        simp only [Function.update_self, Option.some.injEq] at hi
        rw [← hi, hv]
      · rw [Function.update_of_ne hiv] at hi
        exact hext i b hi
    · refine ihT (Function.update ρ v (some true)) hT col hcol ?_
      intro i b hi
      by_cases hiv : i = v
      · subst hiv
        simp only [Function.update_self, Option.some.injEq] at hi
        rw [← hi, hv]
      · rw [Function.update_of_ne hiv] at hi
        exact hext i b hi

/-- Corollary: a verified refutation from the empty assignment proves `¬ Is010Colorable G`. -/
theorem uncolorable_of_refutation {n : ℕ} (G : KSGraph n) (pf : RefutationTree n)
    (h : verifyRefutation G (fun _ => none) pf = true) : ¬ Is010Colorable G := by
  rintro ⟨col, hcol⟩
  exact verifyRefutation_sound G (fun _ => none) pf h col hcol (by intro i b hi; cases hi)

/-! ### Exact Geometric Definitions in `ℝ³` and `ℂ³` -/

/-- Standard Euclidean inner product in `ℝ³`. -/
def realDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product in `ℝ³`. -/
def realCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Standard Hermitian inner product in `ℂ³`: `⟨u, v⟩ = ∑ u_k^* v_k`. -/
def complexDot (u v : Fin 3 → ℂ) : ℂ :=
  starRingEnd ℂ (u 0) * v 0 + starRingEnd ℂ (u 1) * v 1 + starRingEnd ℂ (u 2) * v 2

/-- Bilinear cross product in `ℂ³` (vanishes iff `u` and `v` are `ℂ`-linearly dependent). -/
def complexCross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Referee-proof definition of a 3D real Kochen–Specker set in `ℝ³`. -/
def IsKSSetReal (n : ℕ) (V : Fin n → Fin 3 → ℝ) : Prop :=
  (∀ i, V i ≠ 0) ∧
  (∀ i j, i < j → ∀ α : ℝ, V i ≠ α • V j) ∧
  ¬ ∃ c : Fin n → Bool,
      (∀ i j, realDot (V i) (V j) = 0 → ¬ (c i = true ∧ c j = true)) ∧
      (∀ i j k, realDot (V i) (V j) = 0 → realDot (V i) (V k) = 0 → realDot (V j) (V k) = 0 →
        c i = true ∨ c j = true ∨ c k = true)

/-- Referee-proof definition of a 3D complex Kochen–Specker set in `ℂ³`
    (under Hermitian orthogonality `⟨u, v⟩ = 0`). -/
def IsKSSetComplex (n : ℕ) (V : Fin n → Fin 3 → ℂ) : Prop :=
  (∀ i, V i ≠ 0) ∧
  (∀ i j, i < j → ∀ α : ℂ, V i ≠ α • V j) ∧
  ¬ ∃ c : Fin n → Bool,
      (∀ i j, complexDot (V i) (V j) = 0 → ¬ (c i = true ∧ c j = true)) ∧
      (∀ i j k, complexDot (V i) (V j) = 0 → complexDot (V i) (V k) = 0 →
        complexDot (V j) (V k) = 0 → c i = true ∨ c j = true ∨ c k = true)

/-! ### Computable Ring Vector Operations & Master Bridge Theorems -/

/-- Compact 3-tuple representation for fast kernel-checked ring arithmetic. -/
abbrev Vec3 (R : Type*) := R × R × R

def vec3ToFin {R S : Type*} (f : R → S) (v : Vec3 R) : Fin 3 → S :=
  ![f v.1, f v.2.1, f v.2.2]

def vec3IsNonzero {R : Type*} [Zero R] [DecidableEq R] (v : Vec3 R) : Bool :=
  (v.1 != 0) || (v.2.1 != 0) || (v.2.2 != 0)

def vec3Dot {R : Type*} [Add R] [Mul R] (u v : Vec3 R) : R :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def vec3DotConj {R : Type*} [Add R] [Mul R] (conj : R → R) (u v : Vec3 R) : R :=
  conj u.1 * v.1 + conj u.2.1 * v.2.1 + conj u.2.2 * v.2.2

def vec3Cross {R : Type*} [Sub R] [Mul R] (u v : Vec3 R) : Vec3 R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Computable check that all `n` rays are nonzero, pairwise non-collinear, and respect all
    edges and triangles of `G` (real/bilinear dot product). -/
def checkRealGeometry {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (G : KSGraph n) (V : Fin n → Vec3 R) : Bool :=
  (List.finRange n).all (fun i => vec3IsNonzero (V i)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i < j then vec3IsNonzero (vec3Cross (V i) (V j)) else true)) &&
  G.edges.all (fun e => vec3Dot (V e.1) (V e.2) == 0) &&
  G.triangles.all (fun t =>
    (vec3Dot (V t.1) (V t.2.1) == 0) &&
    (vec3Dot (V t.1) (V t.2.2) == 0) &&
    (vec3Dot (V t.2.1) (V t.2.2) == 0))

/-- Computable check that all `n` complex rays are nonzero, pairwise non-collinear, and
    respect all edges and triangles of `G` under Hermitian orthogonality `vec3DotConj`. -/
def checkComplexGeometry {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (conj : R → R) (G : KSGraph n) (V : Fin n → Vec3 R) : Bool :=
  (List.finRange n).all (fun i => vec3IsNonzero (V i)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i < j then vec3IsNonzero (vec3Cross (V i) (V j)) else true)) &&
  G.edges.all (fun e => vec3DotConj conj (V e.1) (V e.2) == 0) &&
  G.triangles.all (fun t =>
    (vec3DotConj conj (V t.1) (V t.2.1) == 0) &&
    (vec3DotConj conj (V t.1) (V t.2.2) == 0) &&
    (vec3DotConj conj (V t.2.1) (V t.2.2) == 0))

private lemma vec3ToFin_ne_zero {R S : Type*} [CommRing R] [DecidableEq R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {v : Vec3 R}
    (hv : vec3IsNonzero v = true) : vec3ToFin f v ≠ 0 := by
  intro h0
  have h1 : f v.1 = 0 := by simpa [vec3ToFin] using congrFun h0 0
  have h2 : f v.2.1 = 0 := by simpa [vec3ToFin] using congrFun h0 1
  have h3 : f v.2.2 = 0 := by simpa [vec3ToFin] using congrFun h0 2
  have hv1 : v.1 = 0 := hf (by rw [h1, map_zero])
  have hv2 : v.2.1 = 0 := hf (by rw [h2, map_zero])
  have hv3 : v.2.2 = 0 := hf (by rw [h3, map_zero])
  simp [vec3IsNonzero, hv1, hv2, hv3] at hv

private lemma vec3Cross_ne_collinear {R S : Type*} [CommRing R] [DecidableEq R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {u v : Vec3 R}
    (hcross : vec3IsNonzero (vec3Cross u v) = true) :
    ∀ α : S, vec3ToFin f u ≠ α • vec3ToFin f v := by
  intro α heq
  have h0 : f u.1 = α * f v.1 := by simpa [vec3ToFin] using congrFun heq 0
  have h1 : f u.2.1 = α * f v.2.1 := by simpa [vec3ToFin] using congrFun heq 1
  have h2 : f u.2.2 = α * f v.2.2 := by simpa [vec3ToFin] using congrFun heq 2
  have hc0 : f (vec3Cross u v).1 = 0 := by
    simp only [vec3Cross, map_sub, map_mul, h1, h2]; ring
  have hc1 : f (vec3Cross u v).2.1 = 0 := by
    simp only [vec3Cross, map_sub, map_mul, h0, h2]; ring
  have hc2 : f (vec3Cross u v).2.2 = 0 := by
    simp only [vec3Cross, map_sub, map_mul, h0, h1]; ring
  have hz0 : (vec3Cross u v).1 = 0 := hf (by rw [hc0, map_zero])
  have hz1 : (vec3Cross u v).2.1 = 0 := hf (by rw [hc1, map_zero])
  have hz2 : (vec3Cross u v).2.2 = 0 := hf (by rw [hc2, map_zero])
  simp [vec3IsNonzero, hz0, hz1, hz2] at hcross

private lemma realDot_of_vec3Dot {R : Type*} [CommRing R] (f : R →+* ℝ) {u v : Vec3 R}
    (h : vec3Dot u v = 0) : realDot (vec3ToFin f u) (vec3ToFin f v) = 0 := by
  have hf := congrArg f h
  simp only [vec3Dot, map_add, map_mul, map_zero] at hf
  simpa [realDot, vec3ToFin] using hf

private lemma complexDot_of_vec3DotConj {R : Type*} [CommRing R] (conj : R → R)
    (f : R →+* ℂ) (hconj : ∀ x, f (conj x) = starRingEnd ℂ (f x)) {u v : Vec3 R}
    (h : vec3DotConj conj u v = 0) : complexDot (vec3ToFin f u) (vec3ToFin f v) = 0 := by
  have hf := congrArg f h
  simp only [vec3DotConj, map_add, map_mul, map_zero, hconj] at hf
  simpa [complexDot, vec3ToFin] using hf

/-- **Master Real KS Certification Theorem.**
    Any ring `R` with an injective homomorphism `f : R →+* ℝ`, a ray list `V : Fin n → Vec3 R`,
    an orthogonality graph `G`, and a `RefutationTree` passing `checkRealGeometry` and
    `verifyRefutation` certifies a genuine Kochen–Specker set in `ℝ³`. -/
theorem isKSSetReal_of_cert {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (f : R →+* ℝ) (hf : Function.Injective f)
    (G : KSGraph n) (V : Fin n → Vec3 R) (pf : RefutationTree n)
    (hgeom : checkRealGeometry G V = true)
    (href : verifyRefutation G (fun _ => none) pf = true) :
    IsKSSetReal n (fun i => vec3ToFin f (V i)) := by
  simp only [checkRealGeometry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hgeom
  rcases hgeom with ⟨⟨⟨hnz, hnc⟩, hedges⟩, htris⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact vec3ToFin_ne_zero f hf (hnz i (List.mem_finRange i))
  · intro i j hij
    have hpair := hnc i (List.mem_finRange i) j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at hpair
    exact vec3Cross_ne_collinear f hf hpair
  · rintro ⟨col, hedge_col, htri_col⟩
    apply uncolorable_of_refutation G pf href
    refine ⟨col, ?_, ?_⟩
    · intro e he
      exact hedge_col e.1 e.2 (realDot_of_vec3Dot f (hedges e he))
    · intro t ht
      rcases htris t ht with ⟨⟨h12, h13⟩, h23⟩
      exact htri_col t.1 t.2.1 t.2.2
        (realDot_of_vec3Dot f h12) (realDot_of_vec3Dot f h13) (realDot_of_vec3Dot f h23)

/-- **Master Complex KS Certification Theorem.**
    Any ring `R` with conjugation `conj` and an injective star-preserving homomorphism
    `f : R →+* ℂ`, a ray list `V : Fin n → Vec3 R`, an orthogonality graph `G`, and a
    `RefutationTree` passing `checkComplexGeometry` and `verifyRefutation` certifies a
    genuine complex Kochen–Specker set in `ℂ³`. -/
theorem isKSSetComplex_of_cert {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (conj : R → R) (f : R →+* ℂ) (hf : Function.Injective f)
    (hconj : ∀ x, f (conj x) = starRingEnd ℂ (f x))
    (G : KSGraph n) (V : Fin n → Vec3 R) (pf : RefutationTree n)
    (hgeom : checkComplexGeometry conj G V = true)
    (href : verifyRefutation G (fun _ => none) pf = true) :
    IsKSSetComplex n (fun i => vec3ToFin f (V i)) := by
  simp only [checkComplexGeometry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hgeom
  rcases hgeom with ⟨⟨⟨hnz, hnc⟩, hedges⟩, htris⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact vec3ToFin_ne_zero f hf (hnz i (List.mem_finRange i))
  · intro i j hij
    have hpair := hnc i (List.mem_finRange i) j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at hpair
    exact vec3Cross_ne_collinear f hf hpair
  · rintro ⟨col, hedge_col, htri_col⟩
    apply uncolorable_of_refutation G pf href
    refine ⟨col, ?_, ?_⟩
    · intro e he
      exact hedge_col e.1 e.2 (complexDot_of_vec3DotConj conj f hconj (hedges e he))
    · intro t ht
      rcases htris t ht with ⟨⟨h12, h13⟩, h23⟩
      exact htri_col t.1 t.2.1 t.2.2
        (complexDot_of_vec3DotConj conj f hconj h12)
        (complexDot_of_vec3DotConj conj f hconj h13)
        (complexDot_of_vec3DotConj conj f hconj h23)

/-- Bargmann 3-vector invariant `⟨u, v⟩ ⟨v, w⟩ ⟨w, u⟩` in `ℂ³`.
    A non-zero imaginary part witnesses essential complexity (no unitary maps `{u,v,w}` to
    real rays up to phase). -/
def bargmann3 (u v w : Fin 3 → ℂ) : ℂ :=
  complexDot u v * complexDot v w * complexDot w u

/-- If three complex vectors are phase-scaled images of real vectors under an isometry
    preserving `complexDot`, their Bargmann invariant is real (`im = 0`). -/
theorem bargmann3_im_eq_zero_of_real_unitary
    (u v w : Fin 3 → ℂ) (r₁ r₂ r₃ : Fin 3 → ℝ) (α β γ : ℂ)
    (huv : complexDot u v = starRingEnd ℂ α * β * (realDot r₁ r₂ : ℂ))
    (hvw : complexDot v w = starRingEnd ℂ β * γ * (realDot r₂ r₃ : ℂ))
    (hwu : complexDot w u = starRingEnd ℂ γ * α * (realDot r₃ r₁ : ℂ)) :
    (bargmann3 u v w).im = 0 := by
  have hnorm : ∀ z : ℂ, starRingEnd ℂ z * z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    intro z
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hB : bargmann3 u v w =
      (((α.re ^ 2 + α.im ^ 2) * (β.re ^ 2 + β.im ^ 2) * (γ.re ^ 2 + γ.im ^ 2) *
        realDot r₁ r₂ * realDot r₂ r₃ * realDot r₃ r₁ : ℝ) : ℂ) := by
    unfold bargmann3
    rw [huv, hvw, hwu]
    have hrearr :
        (starRingEnd ℂ α * β * (realDot r₁ r₂ : ℂ)) *
        (starRingEnd ℂ β * γ * (realDot r₂ r₃ : ℂ)) *
        (starRingEnd ℂ γ * α * (realDot r₃ r₁ : ℂ))
        = (starRingEnd ℂ α * α) * (starRingEnd ℂ β * β) * (starRingEnd ℂ γ * γ) *
          (realDot r₁ r₂ : ℂ) * (realDot r₂ r₃ : ℂ) * (realDot r₃ r₁ : ℂ) := by ring
    rw [hrearr, hnorm α, hnorm β, hnorm γ]
    push_cast
    ring
  rw [hB]
  exact Complex.ofReal_im _

end KS31
