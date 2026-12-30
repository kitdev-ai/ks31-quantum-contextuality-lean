import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Exact Computable Algebraic Rings for 3D Kochen–Specker Verification

This module defines computable rings with exact `CommRing` and `DecidableEq` instances and
proved-injective ring homomorphisms into `ℝ` and `ℂ`:

* `QuadInt d` (`ℤ[√d]`) with `toRealHom : QuadInt d →+* ℝ`
* `BiquadInt d₁ d₂` (`ℤ[√d₁, √d₂]`) with `toRealHom : BiquadInt d₁ d₂ →+* ℝ`
* `ComplexQuadInt d` (`ℤ[i, √d]`) with exact conjugation `conj` and
  `toComplexHom : ComplexQuadInt d →+* ℂ`

Injectivity allows kernel-checked (`decide`) non-zero checks in the computable ring to imply
genuine non-collinearity (`v_i × v_j ≠ 0`) in `ℝ³` or `ℂ³`, with zero `sorry`, zero custom
axioms, and zero `native_decide`.
-/

namespace KS31

/-- Exact quadratic integer ring `ℤ[√d] = { a + b√d | a, b ∈ ℤ }`. -/
@[ext]
structure QuadInt (d : ℤ) where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace QuadInt

variable {d : ℤ}

def zero : QuadInt d := ⟨0, 0⟩
def one : QuadInt d := ⟨1, 0⟩
def ofInt (n : ℤ) : QuadInt d := ⟨n, 0⟩
def sqrtGen : QuadInt d := ⟨0, 1⟩
def neg (x : QuadInt d) : QuadInt d := ⟨-x.a, -x.b⟩
def add (x y : QuadInt d) : QuadInt d := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QuadInt d) : QuadInt d := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : QuadInt d) : QuadInt d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero (QuadInt d) := ⟨zero⟩
instance : One (QuadInt d) := ⟨one⟩
instance : Neg (QuadInt d) := ⟨neg⟩
instance : Add (QuadInt d) := ⟨add⟩
instance : Sub (QuadInt d) := ⟨sub⟩
instance : Mul (QuadInt d) := ⟨mul⟩

@[simp] lemma zero_a : (0 : QuadInt d).a = 0 := rfl
@[simp] lemma zero_b : (0 : QuadInt d).b = 0 := rfl
@[simp] lemma one_a : (1 : QuadInt d).a = 1 := rfl
@[simp] lemma one_b : (1 : QuadInt d).b = 0 := rfl
@[simp] lemma neg_a (x : QuadInt d) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : QuadInt d) : (-x).b = -x.b := rfl
@[simp] lemma add_a (x y : QuadInt d) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : QuadInt d) : (x + y).b = x.b + y.b := rfl
@[simp] lemma sub_a (x y : QuadInt d) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : QuadInt d) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : QuadInt d) : (x * y).a = x.a * y.a + d * x.b * y.b := rfl
@[simp] lemma mul_b (x y : QuadInt d) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing (QuadInt d) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Canonical embedding `ℤ[√d] → ℝ`, sending `⟨a, b⟩ ↦ a + b√d`. -/
noncomputable def toReal (x : QuadInt d) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt (d : ℝ)

@[simp] lemma toReal_zero : (0 : QuadInt d).toReal = 0 := by
  simp [toReal]

@[simp] lemma toReal_one : (1 : QuadInt d).toReal = 1 := by
  simp [toReal]

@[simp] lemma toReal_add (x y : QuadInt d) : (x + y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add_a, add_b, Int.cast_add]
  ring

@[simp] lemma toReal_sub (x y : QuadInt d) : (x - y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub_a, sub_b, Int.cast_sub]
  ring

@[simp] lemma toReal_neg (x : QuadInt d) : (-x).toReal = -x.toReal := by
  simp only [toReal, neg_a, neg_b, Int.cast_neg]
  ring

lemma toReal_mul (hd : 0 ≤ d) (x y : QuadInt d) :
    (x * y).toReal = x.toReal * y.toReal := by
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd'
  simp only [toReal, mul_a, mul_b, Int.cast_add, Int.cast_mul]
  calc
    (x.a : ℝ) * (y.a : ℝ) + (d : ℝ) * (x.b : ℝ) * (y.b : ℝ) +
        ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt (d : ℝ)
      = (x.a : ℝ) * (y.a : ℝ) +
          (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (x.b : ℝ) * (y.b : ℝ) +
          ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt (d : ℝ) := by rw [hsq]
    _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt (d : ℝ)) *
          ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt (d : ℝ)) := by ring

/-- Ring homomorphism `ℤ[√d] →+* ℝ` for `d ≥ 0`. -/
noncomputable def toRealHom (hd : 0 ≤ d) : QuadInt d →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul hd
  map_zero' := toReal_zero
  map_add' := toReal_add

/-- Injectivity kernel lemma: if `√d` is irrational, `a + b√d = 0 ↔ a = 0 ∧ b = 0`. -/
theorem toReal_eq_zero_iff (hd : Irrational (Real.sqrt (d : ℝ))) (x : QuadInt d) :
    x.toReal = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_cases hb : x.b = 0
    · have ha : (x.a : ℝ) = 0 := by simpa [toReal, hb] using hx
      have ha' : x.a = 0 := by exact_mod_cast ha
      ext <;> assumption
    · exfalso
      have hbR : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hsqrt : Real.sqrt (d : ℝ) = ((-x.a : ℚ) / (x.b : ℚ) : ℚ) := by
        push_cast
        field_simp [hbR]
        linarith [show (x.a : ℝ) + (x.b : ℝ) * Real.sqrt (d : ℝ) = 0 from hx]
      exact hd ⟨(-x.a : ℚ) / (x.b : ℚ), hsqrt.symm⟩
  · rintro rfl
    exact toReal_zero

theorem toRealHom_injective (hd0 : 0 ≤ d) (hd : Irrational (Real.sqrt (d : ℝ))) :
    Function.Injective (toRealHom hd0) := by
  intro x y hxy
  have hsub : (x - y).toReal = 0 := by
    rw [toReal_sub]
    exact sub_eq_zero.mpr hxy
  have h0 : x - y = 0 := (toReal_eq_zero_iff hd (x - y)).mp hsub
  exact sub_eq_zero.mp h0

end QuadInt

/-- Exact biquadratic integer ring `ℤ[√d₁, √d₂] = { a + b√d₁ + c√d₂ + e√d₁√d₂ }`. -/
@[ext]
structure BiquadInt (d₁ d₂ : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  deriving DecidableEq, Repr

namespace BiquadInt

variable {d₁ d₂ : ℤ}

def zero : BiquadInt d₁ d₂ := ⟨0, 0, 0, 0⟩
def one : BiquadInt d₁ d₂ := ⟨1, 0, 0, 0⟩
def ofInt (n : ℤ) : BiquadInt d₁ d₂ := ⟨n, 0, 0, 0⟩
def neg (x : BiquadInt d₁ d₂) : BiquadInt d₁ d₂ := ⟨-x.a, -x.b, -x.c, -x.e⟩
def add (x y : BiquadInt d₁ d₂) : BiquadInt d₁ d₂ :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩
def sub (x y : BiquadInt d₁ d₂) : BiquadInt d₁ d₂ :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.e - y.e⟩
def mul (x y : BiquadInt d₁ d₂) : BiquadInt d₁ d₂ :=
  ⟨x.a * y.a + d₁ * x.b * y.b + d₂ * x.c * y.c + d₁ * d₂ * x.e * y.e,
   x.a * y.b + x.b * y.a + d₂ * (x.c * y.e + x.e * y.c),
   x.a * y.c + x.c * y.a + d₁ * (x.b * y.e + x.e * y.b),
   x.a * y.e + x.e * y.a + x.b * y.c + x.c * y.b⟩

instance : Zero (BiquadInt d₁ d₂) := ⟨zero⟩
instance : One (BiquadInt d₁ d₂) := ⟨one⟩
instance : Neg (BiquadInt d₁ d₂) := ⟨neg⟩
instance : Add (BiquadInt d₁ d₂) := ⟨add⟩
instance : Sub (BiquadInt d₁ d₂) := ⟨sub⟩
instance : Mul (BiquadInt d₁ d₂) := ⟨mul⟩

@[simp] lemma zero_a : (0 : BiquadInt d₁ d₂).a = 0 := rfl
@[simp] lemma zero_b : (0 : BiquadInt d₁ d₂).b = 0 := rfl
@[simp] lemma zero_c : (0 : BiquadInt d₁ d₂).c = 0 := rfl
@[simp] lemma zero_e : (0 : BiquadInt d₁ d₂).e = 0 := rfl
@[simp] lemma one_a : (1 : BiquadInt d₁ d₂).a = 1 := rfl
@[simp] lemma one_b : (1 : BiquadInt d₁ d₂).b = 0 := rfl
@[simp] lemma one_c : (1 : BiquadInt d₁ d₂).c = 0 := rfl
@[simp] lemma one_e : (1 : BiquadInt d₁ d₂).e = 0 := rfl
@[simp] lemma neg_a (x : BiquadInt d₁ d₂) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : BiquadInt d₁ d₂) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : BiquadInt d₁ d₂) : (-x).c = -x.c := rfl
@[simp] lemma neg_e (x : BiquadInt d₁ d₂) : (-x).e = -x.e := rfl
@[simp] lemma add_a (x y : BiquadInt d₁ d₂) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : BiquadInt d₁ d₂) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : BiquadInt d₁ d₂) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_e (x y : BiquadInt d₁ d₂) : (x + y).e = x.e + y.e := rfl
@[simp] lemma sub_a (x y : BiquadInt d₁ d₂) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : BiquadInt d₁ d₂) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : BiquadInt d₁ d₂) : (x - y).c = x.c - y.c := rfl
@[simp] lemma sub_e (x y : BiquadInt d₁ d₂) : (x - y).e = x.e - y.e := rfl
@[simp] lemma mul_a (x y : BiquadInt d₁ d₂) :
    (x * y).a = x.a * y.a + d₁ * x.b * y.b + d₂ * x.c * y.c + d₁ * d₂ * x.e * y.e := rfl
@[simp] lemma mul_b (x y : BiquadInt d₁ d₂) :
    (x * y).b = x.a * y.b + x.b * y.a + d₂ * (x.c * y.e + x.e * y.c) := rfl
@[simp] lemma mul_c (x y : BiquadInt d₁ d₂) :
    (x * y).c = x.a * y.c + x.c * y.a + d₁ * (x.b * y.e + x.e * y.b) := rfl
@[simp] lemma mul_e (x y : BiquadInt d₁ d₂) :
    (x * y).e = x.a * y.e + x.e * y.a + x.b * y.c + x.c * y.b := rfl

instance : CommRing (BiquadInt d₁ d₂) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Canonical embedding `ℤ[√d₁, √d₂] → ℝ`. -/
noncomputable def toReal (x : BiquadInt d₁ d₂) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt (d₁ : ℝ) +
    (x.c : ℝ) * Real.sqrt (d₂ : ℝ) +
    (x.e : ℝ) * Real.sqrt (d₁ : ℝ) * Real.sqrt (d₂ : ℝ)

@[simp] lemma toReal_zero : (0 : BiquadInt d₁ d₂).toReal = 0 := by simp [toReal]
@[simp] lemma toReal_one : (1 : BiquadInt d₁ d₂).toReal = 1 := by simp [toReal]

@[simp] lemma toReal_add (x y : BiquadInt d₁ d₂) :
    (x + y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add_a, add_b, add_c, add_e, Int.cast_add]
  ring

@[simp] lemma toReal_sub (x y : BiquadInt d₁ d₂) :
    (x - y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub_a, sub_b, sub_c, sub_e, Int.cast_sub]
  ring

lemma toReal_mul (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (x y : BiquadInt d₁ d₂) :
    (x * y).toReal = x.toReal * y.toReal := by
  have h1' : (0 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h2
  have hs1 : Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ) = (d₁ : ℝ) := Real.mul_self_sqrt h1'
  have hs2 : Real.sqrt (d₂ : ℝ) * Real.sqrt (d₂ : ℝ) = (d₂ : ℝ) := Real.mul_self_sqrt h2'
  simp only [toReal, mul_a, mul_b, mul_c, mul_e, Int.cast_add, Int.cast_mul]
  generalize hs1_v : Real.sqrt (d₁ : ℝ) = s1 at hs1 ⊢
  generalize hs2_v : Real.sqrt (d₂ : ℝ) = s2 at hs2 ⊢
  have : ((x.a : ℝ) + (x.b : ℝ) * s1 + (x.c : ℝ) * s2 + (x.e : ℝ) * s1 * s2) *
         ((y.a : ℝ) + (y.b : ℝ) * s1 + (y.c : ℝ) * s2 + (y.e : ℝ) * s1 * s2)
       = ((x.a : ℝ) * (y.a : ℝ) + (s1 * s1) * (x.b : ℝ) * (y.b : ℝ) +
          (s2 * s2) * (x.c : ℝ) * (y.c : ℝ) + (s1 * s1) * (s2 * s2) * (x.e : ℝ) * (y.e : ℝ)) +
         ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ) +
          (s2 * s2) * ((x.c : ℝ) * (y.e : ℝ) + (x.e : ℝ) * (y.c : ℝ))) * s1 +
         ((x.a : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.a : ℝ) +
          (s1 * s1) * ((x.b : ℝ) * (y.e : ℝ) + (x.e : ℝ) * (y.b : ℝ))) * s2 +
         ((x.a : ℝ) * (y.e : ℝ) + (x.e : ℝ) * (y.a : ℝ) +
          (x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * s1 * s2 := by ring
  rw [this, hs1, hs2]

/-- Ring homomorphism `ℤ[√d₁, √d₂] →+* ℝ` for `d₁, d₂ ≥ 0`. -/
noncomputable def toRealHom (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) : BiquadInt d₁ d₂ →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul h1 h2
  map_zero' := toReal_zero
  map_add' := toReal_add

/-- Elementary injectivity of `ℤ[√d₁, √d₂] → ℝ` when `√d₁, √d₂, √(d₁d₂)` are irrational. -/
theorem toReal_eq_zero_iff (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂)
    (hi1 : Irrational (Real.sqrt (d₁ : ℝ)))
    (hi2 : Irrational (Real.sqrt (d₂ : ℝ)))
    (hi12 : Irrational (Real.sqrt ((d₁ * d₂ : ℤ) : ℝ)))
    (x : BiquadInt d₁ d₂) :
    x.toReal = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h1R : (0 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast h1
    have h2R : (0 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h2
    have hs1 : Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ) = (d₁ : ℝ) := Real.mul_self_sqrt h1R
    have hs2 : Real.sqrt (d₂ : ℝ) * Real.sqrt (d₂ : ℝ) = (d₂ : ℝ) := Real.mul_self_sqrt h2R
    have hs12 : Real.sqrt (d₁ : ℝ) * Real.sqrt (d₂ : ℝ) = Real.sqrt ((d₁ * d₂ : ℤ) : ℝ) := by
      rw [Int.cast_mul, Real.sqrt_mul h1R]
    by_cases hce : x.c = 0 ∧ x.e = 0
    · rcases hce with ⟨hc, he⟩
      have hq : (QuadInt.mk (d := d₁) x.a x.b).toReal = 0 := by
        simpa [toReal, QuadInt.toReal, hc, he] using hx
      have hq0 : QuadInt.mk (d := d₁) x.a x.b = 0 := (QuadInt.toReal_eq_zero_iff hi1 _).mp hq
      have ha : x.a = 0 := congrArg QuadInt.a hq0
      have hb : x.b = 0 := congrArg QuadInt.b hq0
      ext <;> assumption
    · exfalso
      -- First prove c^2 - d₁ e^2 ≠ 0
      have hnorm : x.c * x.c - d₁ * x.e * x.e ≠ 0 := by
        intro h0
        have he0 : x.e ≠ 0 := by
          intro he
          have hc2 : x.c * x.c = 0 := by simpa [he] using h0
          have hc : x.c = 0 := mul_self_eq_zero.mp hc2
          exact hce ⟨hc, he⟩
        have hce_eq : (x.c : ℝ) - (x.e : ℝ) * Real.sqrt (d₁ : ℝ) = 0 ∨
                      (x.c : ℝ) + (x.e : ℝ) * Real.sqrt (d₁ : ℝ) = 0 := by
          apply mul_eq_zero.mp
          have h0R : (x.c : ℝ) * (x.c : ℝ) - (d₁ : ℝ) * (x.e : ℝ) * (x.e : ℝ) = 0 := by
            exact_mod_cast h0
          calc
            ((x.c : ℝ) - (x.e : ℝ) * Real.sqrt (d₁ : ℝ)) *
                ((x.c : ℝ) + (x.e : ℝ) * Real.sqrt (d₁ : ℝ))
              = (x.c : ℝ) * (x.c : ℝ) -
                  (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ)) * (x.e : ℝ) * (x.e : ℝ) := by ring
            _ = (x.c : ℝ) * (x.c : ℝ) - (d₁ : ℝ) * (x.e : ℝ) * (x.e : ℝ) := by rw [hs1]
            _ = 0 := h0R
        rcases hce_eq with hminus | hplus
        · have hq0 := (QuadInt.toReal_eq_zero_iff hi1 ⟨x.c, -x.e⟩).mp (by
            simpa [QuadInt.toReal, sub_eq_add_neg] using hminus)
          exact he0 (neg_eq_zero.mp (congrArg QuadInt.b hq0))
        · have hq0 := (QuadInt.toReal_eq_zero_iff hi1 ⟨x.c, x.e⟩).mp (by
            simpa [QuadInt.toReal] using hplus)
          exact he0 (congrArg QuadInt.b hq0)
      -- Multiply (a + b√d₁) + (c + e√d₁)√d₂ = 0 by (c - e√d₁) to get P + Q√d₁ = R√d₂
      set P : ℤ := x.a * x.c - d₁ * x.b * x.e
      set Q : ℤ := x.b * x.c - x.a * x.e
      set R : ℤ := -(x.c * x.c - d₁ * x.e * x.e)
      have hR : R ≠ 0 := neg_ne_zero.mpr hnorm
      have hlin : (P : ℝ) + (Q : ℝ) * Real.sqrt (d₁ : ℝ) = (R : ℝ) * Real.sqrt (d₂ : ℝ) := by
        have hmul : ((x.c : ℝ) - (x.e : ℝ) * Real.sqrt (d₁ : ℝ)) * x.toReal = 0 := by
          rw [hx, mul_zero]
        have hexp :
            ((x.c : ℝ) - (x.e : ℝ) * Real.sqrt (d₁ : ℝ)) * x.toReal =
              (P : ℝ) + (Q : ℝ) * Real.sqrt (d₁ : ℝ) - (R : ℝ) * Real.sqrt (d₂ : ℝ) := by
          simp only [toReal, P, Q, R, Int.cast_neg, Int.cast_sub, Int.cast_mul]
          have hpol :
              ((x.c : ℝ) - (x.e : ℝ) * Real.sqrt (d₁ : ℝ)) *
                ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt (d₁ : ℝ) +
                  (x.c : ℝ) * Real.sqrt (d₂ : ℝ) +
                  (x.e : ℝ) * Real.sqrt (d₁ : ℝ) * Real.sqrt (d₂ : ℝ))
              = (x.a : ℝ) * (x.c : ℝ) -
                  (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ)) * (x.b : ℝ) * (x.e : ℝ) +
                ((x.b : ℝ) * (x.c : ℝ) - (x.a : ℝ) * (x.e : ℝ)) * Real.sqrt (d₁ : ℝ) -
                -((x.c : ℝ) * (x.c : ℝ) -
                  (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ)) * (x.e : ℝ) * (x.e : ℝ)) *
                  Real.sqrt (d₂ : ℝ) := by ring
          rw [hpol, hs1]
        linarith
      by_cases hP : P = 0
      · -- Q√d₁ = R√d₂; multiply by √d₁ to get Q d₁ = R √(d₁ d₂)
        have hQR : (Q : ℝ) * Real.sqrt (d₁ : ℝ) = (R : ℝ) * Real.sqrt (d₂ : ℝ) := by
          simpa [hP] using hlin
        have h12eq : (Q : ℝ) * (d₁ : ℝ) = (R : ℝ) * Real.sqrt ((d₁ * d₂ : ℤ) : ℝ) := by
          calc
            (Q : ℝ) * (d₁ : ℝ)
              = (Q : ℝ) * (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ)) := by rw [hs1]
            _ = ((Q : ℝ) * Real.sqrt (d₁ : ℝ)) * Real.sqrt (d₁ : ℝ) := by ring
            _ = ((R : ℝ) * Real.sqrt (d₂ : ℝ)) * Real.sqrt (d₁ : ℝ) := by rw [hQR]
            _ = (R : ℝ) * (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₂ : ℝ)) := by ring
            _ = (R : ℝ) * Real.sqrt ((d₁ * d₂ : ℤ) : ℝ) := by rw [hs12]
        have hq0 := (QuadInt.toReal_eq_zero_iff hi12 ⟨Q * d₁, -R⟩).mp (by
          simp only [QuadInt.toReal, Int.cast_mul, Int.cast_neg] at h12eq ⊢
          linarith)
        exact hR (neg_eq_zero.mp (congrArg QuadInt.b hq0))
      · by_cases hQ : Q = 0
        · -- P = R √d₂
          have hq0 := (QuadInt.toReal_eq_zero_iff hi2 ⟨P, -R⟩).mp (by
            simp only [QuadInt.toReal, Int.cast_neg]
            have : (P : ℝ) = (R : ℝ) * Real.sqrt (d₂ : ℝ) := by simpa [hQ] using hlin
            linarith)
          exact hR (neg_eq_zero.mp (congrArg QuadInt.b hq0))
        · -- Both P, Q ≠ 0: square P + Q√d₁ = R√d₂ to get (P² + d₁Q² - d₂R²) + 2PQ√d₁ = 0
          have hsq : ((P : ℝ) + (Q : ℝ) * Real.sqrt (d₁ : ℝ)) ^ 2 =
                     ((R : ℝ) * Real.sqrt (d₂ : ℝ)) ^ 2 := by rw [hlin]
          have hquad :
              ((P * P + d₁ * Q * Q - d₂ * R * R : ℤ) : ℝ) +
                ((2 * P * Q : ℤ) : ℝ) * Real.sqrt (d₁ : ℝ) = 0 := by
            push_cast
            have hL : ((P : ℝ) + (Q : ℝ) * Real.sqrt (d₁ : ℝ)) ^ 2 =
                (P : ℝ) * (P : ℝ) + (Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ)) * (Q : ℝ) * (Q : ℝ) +
                2 * (P : ℝ) * (Q : ℝ) * Real.sqrt (d₁ : ℝ) := by ring
            have hRr : ((R : ℝ) * Real.sqrt (d₂ : ℝ)) ^ 2 =
                (Real.sqrt (d₂ : ℝ) * Real.sqrt (d₂ : ℝ)) * (R : ℝ) * (R : ℝ) := by ring
            rw [hL, hRr, hs1, hs2] at hsq
            linarith
          have hq0 := (QuadInt.toReal_eq_zero_iff hi1
            ⟨P * P + d₁ * Q * Q - d₂ * R * R, 2 * P * Q⟩).mp hquad
          have h2PQ : (2 : ℤ) * P * Q = 0 := congrArg QuadInt.b hq0
          have : (2 : ℤ) * P * Q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hP) hQ
          exact this h2PQ
  · rintro rfl
    exact toReal_zero

theorem toRealHom_injective (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂)
    (hi1 : Irrational (Real.sqrt (d₁ : ℝ)))
    (hi2 : Irrational (Real.sqrt (d₂ : ℝ)))
    (hi12 : Irrational (Real.sqrt ((d₁ * d₂ : ℤ) : ℝ))) :
    Function.Injective (toRealHom h1 h2) := by
  intro x y hxy
  have hsub : (x - y).toReal = 0 := by
    rw [toReal_sub]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp ((toReal_eq_zero_iff h1 h2 hi1 hi2 hi12 (x - y)).mp hsub)

end BiquadInt

/-- Exact complex quadratic integer ring `ℤ[i, √d] = { re + im · i | re, im ∈ ℤ[√d] }`. -/
@[ext]
structure ComplexQuadInt (d : ℤ) where
  re : QuadInt d
  im : QuadInt d
  deriving DecidableEq, Repr

namespace ComplexQuadInt

variable {d : ℤ}

def zero : ComplexQuadInt d := ⟨0, 0⟩
def one : ComplexQuadInt d := ⟨1, 0⟩
def ofInt (n : ℤ) : ComplexQuadInt d := ⟨QuadInt.ofInt n, 0⟩
def ofQuad (q : QuadInt d) : ComplexQuadInt d := ⟨q, 0⟩
def I : ComplexQuadInt d := ⟨0, 1⟩
def conj (x : ComplexQuadInt d) : ComplexQuadInt d := ⟨x.re, -x.im⟩
def neg (x : ComplexQuadInt d) : ComplexQuadInt d := ⟨-x.re, -x.im⟩
def add (x y : ComplexQuadInt d) : ComplexQuadInt d := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : ComplexQuadInt d) : ComplexQuadInt d := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : ComplexQuadInt d) : ComplexQuadInt d :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Zero (ComplexQuadInt d) := ⟨zero⟩
instance : One (ComplexQuadInt d) := ⟨one⟩
instance : Neg (ComplexQuadInt d) := ⟨neg⟩
instance : Add (ComplexQuadInt d) := ⟨add⟩
instance : Sub (ComplexQuadInt d) := ⟨sub⟩
instance : Mul (ComplexQuadInt d) := ⟨mul⟩

@[simp] lemma zero_re : (0 : ComplexQuadInt d).re = 0 := rfl
@[simp] lemma zero_im : (0 : ComplexQuadInt d).im = 0 := rfl
@[simp] lemma one_re : (1 : ComplexQuadInt d).re = 1 := rfl
@[simp] lemma one_im : (1 : ComplexQuadInt d).im = 0 := rfl
@[simp] lemma conj_re (x : ComplexQuadInt d) : x.conj.re = x.re := rfl
@[simp] lemma conj_im (x : ComplexQuadInt d) : x.conj.im = -x.im := rfl
@[simp] lemma neg_re (x : ComplexQuadInt d) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : ComplexQuadInt d) : (-x).im = -x.im := rfl
@[simp] lemma add_re (x y : ComplexQuadInt d) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : ComplexQuadInt d) : (x + y).im = x.im + y.im := rfl
@[simp] lemma sub_re (x y : ComplexQuadInt d) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : ComplexQuadInt d) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : ComplexQuadInt d) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : ComplexQuadInt d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (ComplexQuadInt d) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Canonical embedding `ℤ[i, √d] → ℂ`. -/
noncomputable def toComplex (x : ComplexQuadInt d) : ℂ :=
  ⟨x.re.toReal, x.im.toReal⟩

@[simp] lemma toComplex_zero : (0 : ComplexQuadInt d).toComplex = 0 := by
  apply Complex.ext <;> simp [toComplex]

@[simp] lemma toComplex_one : (1 : ComplexQuadInt d).toComplex = 1 := by
  apply Complex.ext <;> simp [toComplex]

@[simp] lemma toComplex_add (x y : ComplexQuadInt d) :
    (x + y).toComplex = x.toComplex + y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

@[simp] lemma toComplex_sub (x y : ComplexQuadInt d) :
    (x - y).toComplex = x.toComplex - y.toComplex := by
  apply Complex.ext <;> simp [toComplex]

@[simp] lemma toComplex_neg (x : ComplexQuadInt d) :
    (-x).toComplex = -x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

@[simp] lemma toComplex_conj (x : ComplexQuadInt d) :
    x.conj.toComplex = starRingEnd ℂ x.toComplex := by
  apply Complex.ext <;> simp [toComplex]

lemma toComplex_mul (hd : 0 ≤ d) (x y : ComplexQuadInt d) :
    (x * y).toComplex = x.toComplex * y.toComplex := by
  apply Complex.ext <;> simp [toComplex, QuadInt.toReal_mul hd]

/-- Ring homomorphism `ℤ[i, √d] →+* ℂ` for `d ≥ 0`. -/
noncomputable def toComplexHom (hd : 0 ≤ d) : ComplexQuadInt d →+* ℂ where
  toFun := toComplex
  map_one' := toComplex_one
  map_mul' := toComplex_mul hd
  map_zero' := toComplex_zero
  map_add' := toComplex_add

/-- Injectivity kernel lemma: if `√d` is irrational, `x.toComplex = 0 ↔ x = 0`. -/
theorem toComplex_eq_zero_iff (hd : Irrational (Real.sqrt (d : ℝ))) (x : ComplexQuadInt d) :
    x.toComplex = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hre : x.re.toReal = 0 := by simpa [toComplex] using congrArg Complex.re hx
    have him : x.im.toReal = 0 := by simpa [toComplex] using congrArg Complex.im hx
    apply ComplexQuadInt.ext
    · exact (QuadInt.toReal_eq_zero_iff hd x.re).mp hre
    · exact (QuadInt.toReal_eq_zero_iff hd x.im).mp him
  · rintro rfl
    exact toComplex_zero

theorem toComplexHom_injective (hd0 : 0 ≤ d) (hd : Irrational (Real.sqrt (d : ℝ))) :
    Function.Injective (toComplexHom hd0) := by
  intro x y hxy
  have hsub : (x - y).toComplex = 0 := by
    rw [toComplex_sub]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp ((toComplex_eq_zero_iff hd (x - y)).mp hsub)

end ComplexQuadInt

/-! ### Standard Irrationality Instances for Common KS Rings -/

lemma irrational_sqrt_int_two : Irrational (Real.sqrt ((2 : ℤ) : ℝ)) := by
  simpa using irrational_sqrt_two

lemma irrational_sqrt_int_three : Irrational (Real.sqrt ((3 : ℤ) : ℝ)) := by
  have hp : Nat.Prime 3 := by decide
  simpa using hp.irrational_sqrt

lemma irrational_sqrt_int_five : Irrational (Real.sqrt ((5 : ℤ) : ℝ)) := by
  have hp : Nat.Prime 5 := by decide
  simpa using hp.irrational_sqrt

lemma irrational_sqrt_int_six : Irrational (Real.sqrt ((6 : ℤ) : ℝ)) := by
  have h6 : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨k, hk⟩
    have hlt : k < 3 := by nlinarith
    interval_cases k <;> omega
  simpa using irrational_sqrt_natCast_iff.mpr h6

end KS31
