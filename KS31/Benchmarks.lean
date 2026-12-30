import KS31.AlgebraicRings
import KS31.KS31Verifier

/-!
# Formal Lean 4 Verification of Benchmark 3D Kochen–Specker Sets

Zero `sorry`, zero custom axioms, zero `native_decide` (all computational checks run inside
Lean's kernel via `decide`).

Certified theorems:
1. `ck31_isKSSetReal`: Conway–Kochen 31-ray KS set in `ℤ³ ↪ ℝ³` (71 edges, 17 triads).
2. `peres33_isKSSetReal`: Peres 33-ray KS set in `ℤ[√2]³ ↪ ℝ³` (72 edges, 16 triads).
3. `penrose33_isKSSetComplex`: Penrose 33-ray KS set in `ℤ[i, √2]³ ↪ ℂ³` (72 edges, 16 triads)
   plus `penrose33_bargmann_im_ne_zero` certifying essential complexity (unitary inequivalence
   to any real ray set in `ℝ³`).
-/

set_option linter.style.longLine false

namespace KS31.Benchmarks

/-! ## 1. Conway–Kochen 31 (CK31) in `ℤ³ ↪ ℝ³` -/

def ck31Vecs : Fin 31 → Vec3 ℤ := fun i =>
  match i.val with
  | 0 => (0, 0, 1)
  | 1 => (0, 1, 0)
  | 2 => (1, 0, 0)
  | 3 => (0, 1, 1)
  | 4 => (0, 1, -1)
  | 5 => (1, 0, 1)
  | 6 => (1, 0, -1)
  | 7 => (1, 1, 0)
  | 8 => (1, -1, 0)
  | 9 => (1, 1, 1)
  | 10 => (1, 1, -1)
  | 11 => (1, -1, 1)
  | 12 => (1, -1, -1)
  | 13 => (0, 1, -2)
  | 14 => (0, 2, 1)
  | 15 => (1, -2, 0)
  | 16 => (1, 2, 0)
  | 17 => (1, 0, -2)
  | 18 => (1, 0, 2)
  | 19 => (2, -1, 0)
  | 20 => (2, 0, -1)
  | 21 => (2, 0, 1)
  | 22 => (2, 1, 0)
  | 23 => (1, -2, -1)
  | 24 => (1, -1, 2)
  | 25 => (1, 1, -2)
  | 26 => (1, 2, 1)
  | 27 => (2, -1, -1)
  | 28 => (2, -1, 1)
  | 29 => (2, 1, -1)
  | 30 => (2, 1, 1)
  | _ => (0, 0, 1)

def ck31Graph : KSGraph 31 where
  edges := [
    (0, 1), (0, 2), (0, 7), (0, 8), (0, 15), (0, 16), (0, 19), (0, 22),
    (1, 2), (1, 5), (1, 6), (1, 17), (1, 18), (1, 20), (1, 21), (2, 3),
    (2, 4), (2, 13), (2, 14), (3, 4), (3, 10), (3, 11), (3, 28), (3, 29),
    (4, 9), (4, 12), (4, 27), (4, 30), (5, 6), (5, 10), (5, 12), (5, 23),
    (6, 9), (6, 11), (6, 26), (7, 8), (7, 11), (7, 12), (7, 24), (8, 9),
    (8, 10), (8, 25), (9, 25), (9, 27), (10, 23), (10, 28), (11, 26), (11, 29),
    (12, 24), (12, 30), (13, 14), (13, 23), (13, 26), (14, 24), (14, 25), (15, 22),
    (15, 29), (15, 30), (16, 19), (16, 27), (16, 28), (17, 21), (17, 28), (17, 30),
    (18, 20), (18, 27), (18, 29), (19, 26), (20, 24), (21, 25), (22, 23)
]
  triangles := [
    (0, 1, 2), (0, 7, 8), (0, 15, 22), (0, 16, 19), (1, 5, 6),
    (1, 17, 21), (1, 18, 20), (2, 3, 4), (2, 13, 14), (3, 10, 28),
    (3, 11, 29), (4, 9, 27), (4, 12, 30), (5, 10, 23), (6, 11, 26),
    (7, 12, 24), (8, 9, 25)
]

def ck31Refutation : RefutationTree 31 :=
  .branch 0
    (.propEdge 0 1 ( .propEdge 0 2 ( .propEdge 0 7 ( .propEdge 0 8 (
    .propEdge 0 15 ( .propEdge 0 16 ( .propEdge 0 19 ( .propEdge 0 22 (
    .branch 3
      (.propEdge 3 4 ( .propEdge 3 10 ( .propEdge 3 11 ( .propEdge 3 28 (
      .propEdge 3 29 (
      .branch 5
        (.propEdge 5 6 ( .propEdge 5 12 ( .propEdge 5 23 ( .propTri 4 12 30 (
        .propEdge 30 17 ( .propTri 1 17 21 ( .propEdge 21 25 ( .propTri 6 11 26 (
        .propEdge 26 13 ( .propTri 2 13 14 ( .propEdge 14 24 (
        .conflictTri 7 12 24))))))))))))
        (.propTri 1 5 6 ( .propEdge 6 9 ( .propEdge 6 26 ( .propTri 4 9 27 (
        .propEdge 27 18 ( .propTri 1 18 20 ( .propEdge 20 24 ( .propTri 5 10 23 (
        .propEdge 23 13 ( .propTri 2 13 14 ( .propEdge 14 25 (
        .conflictTri 8 9 25))))))))))))))))))
      (.propTri 2 3 4 ( .propEdge 4 9 ( .propEdge 4 12 ( .propEdge 4 27 (
      .propEdge 4 30 ( .propTri 7 12 24 ( .propEdge 24 14 ( .propEdge 24 20 (
      .propTri 1 20 18 ( .propEdge 18 29 ( .propTri 2 14 13 ( .propEdge 13 23 (
      .propEdge 13 26 ( .propTri 3 29 11 ( .propEdge 11 6 ( .propTri 1 6 5 (
      .propEdge 5 10 ( .propTri 3 10 28 ( .propEdge 28 17 ( .propTri 1 17 21 (
      .propEdge 21 25 ( .conflictTri 8 9 25)))))))))))))))))))))))))))))))
    (.branch 1
      (.propEdge 1 2 ( .propEdge 1 5 ( .propEdge 1 6 ( .propEdge 1 17 (
      .propEdge 1 18 ( .propEdge 1 20 ( .propEdge 1 21 (
      .branch 3
        (.propEdge 3 4 ( .propEdge 3 10 ( .propEdge 3 11 ( .propEdge 3 28 (
        .propEdge 3 29 ( .propTri 5 10 23 ( .propEdge 23 13 ( .propEdge 23 22 (
        .propTri 0 22 15 ( .propEdge 15 30 ( .propTri 2 13 14 ( .propEdge 14 24 (
        .propEdge 14 25 ( .propTri 4 30 12 ( .propEdge 12 7 ( .propTri 0 7 8 (
        .propEdge 8 9 ( .propTri 4 9 27 ( .propEdge 27 16 ( .propTri 0 16 19 (
        .propEdge 19 26 ( .conflictTri 6 11 26))))))))))))))))))))))
        (.propTri 2 3 4 ( .propEdge 4 9 ( .propEdge 4 12 ( .propEdge 4 27 (
        .propEdge 4 30 (
        .branch 7
          (.propEdge 7 8 ( .propEdge 7 11 ( .propEdge 7 24 ( .propTri 3 11 29 (
          .propEdge 29 15 ( .propTri 0 15 22 ( .propEdge 22 23 ( .propTri 5 23 10 (
          .propEdge 10 28 ( .propTri 6 11 26 ( .propEdge 26 13 ( .propEdge 26 19 (
          .propTri 0 19 16 ( .propTri 2 13 14 ( .propEdge 14 25 (
          .conflictTri 8 9 25))))))))))))))))
          (.propTri 0 7 8 ( .propEdge 8 10 ( .propEdge 8 25 ( .propTri 3 10 28 (
          .propEdge 28 16 ( .propTri 0 16 19 ( .propEdge 19 26 ( .propTri 5 10 23 (
          .propEdge 23 13 ( .propEdge 23 22 ( .propTri 0 22 15 ( .propEdge 15 29 (
          .propTri 2 13 14 ( .propEdge 14 24 ( .conflictTri 7 12 24)))))))))))))))))))))))))))))
      (.propTri 0 1 2 ( .propEdge 2 3 ( .propEdge 2 4 ( .propEdge 2 13 (
      .propEdge 2 14 (
      .branch 5
        (.propEdge 5 6 ( .propEdge 5 10 ( .propEdge 5 12 ( .propEdge 5 23 (
        .propTri 3 10 28 ( .propEdge 28 16 ( .propEdge 28 17 ( .propTri 0 16 19 (
        .propEdge 19 26 ( .propTri 1 17 21 ( .propEdge 21 25 ( .propTri 4 12 30 (
        .propEdge 30 15 ( .propTri 0 15 22 ( .propTri 6 26 11 ( .propEdge 11 7 (
        .propEdge 11 29 ( .propTri 0 7 8 ( .propEdge 8 9 ( .propTri 4 9 27 (
        .propEdge 27 18 ( .propTri 1 18 20 ( .propEdge 20 24 (
        .conflictTri 7 12 24))))))))))))))))))))))))
        (.propTri 1 5 6 ( .propEdge 6 9 ( .propEdge 6 11 ( .propEdge 6 26 (
        .propTri 3 11 29 ( .propEdge 29 15 ( .propEdge 29 18 ( .propTri 0 15 22 (
        .propEdge 22 23 ( .propTri 1 18 20 ( .propEdge 20 24 ( .propTri 4 9 27 (
        .propEdge 27 16 ( .propTri 0 16 19 ( .propTri 5 23 10 ( .propEdge 10 8 (
        .propEdge 10 28 ( .propTri 0 8 7 ( .propEdge 7 12 ( .propTri 4 12 30 (
        .propEdge 30 17 ( .propTri 1 17 21 ( .propEdge 21 25 (
        .conflictTri 8 9 25)))))))))))))))))))))))))))))))

/-- Real embedding of Conway–Kochen 31 in `ℝ³`. -/
noncomputable def ck31Real : Fin 31 → Fin 3 → ℝ :=
  fun i => vec3ToFin (Int.castRingHom ℝ) (ck31Vecs i)

lemma ck31_geom_ok : checkRealGeometry ck31Graph ck31Vecs = true := by decide

lemma ck31_ref_ok : verifyRefutation ck31Graph (fun _ => none) ck31Refutation = true := by decide

/-- **Theorem (Conway–Kochen 31):** `ck31Real` is a 31-ray Kochen–Specker set in `ℝ³`. -/
theorem ck31_isKSSetReal : IsKSSetReal 31 ck31Real :=
  isKSSetReal_of_cert (Int.castRingHom ℝ) Int.cast_injective
    ck31Graph ck31Vecs ck31Refutation ck31_geom_ok ck31_ref_ok

/-! ## 2. Peres 33 in `ℤ[√2]³ ↪ ℝ³` -/

private abbrev Q2 := QuadInt 2
private def q0 : Q2 := ⟨0, 0⟩
private def q1 : Q2 := ⟨1, 0⟩
private def qm1 : Q2 := ⟨-1, 0⟩
private def qs2 : Q2 := ⟨0, 1⟩
private def qms2 : Q2 := ⟨0, -1⟩

def peres33Vecs : Fin 33 → Vec3 Q2 := fun i =>
  match i.val with
  | 0 => (q1, q0, q0)
  | 1 => (q0, q1, q0)
  | 2 => (q0, q0, q1)
  | 3 => (q0, q1, q1)
  | 4 => (q0, q1, qm1)
  | 5 => (q1, q0, q1)
  | 6 => (q1, q0, qm1)
  | 7 => (q1, q1, q0)
  | 8 => (q1, qm1, q0)
  | 9 => (q0, q1, qs2)
  | 10 => (q0, q1, qms2)
  | 11 => (q0, qs2, q1)
  | 12 => (q0, qs2, qm1)
  | 13 => (q1, q0, qs2)
  | 14 => (q1, q0, qms2)
  | 15 => (qs2, q0, q1)
  | 16 => (qs2, q0, qm1)
  | 17 => (q1, qs2, q0)
  | 18 => (q1, qms2, q0)
  | 19 => (qs2, q1, q0)
  | 20 => (qs2, qm1, q0)
  | 21 => (q1, q1, qs2)
  | 22 => (q1, q1, qms2)
  | 23 => (q1, qm1, qs2)
  | 24 => (q1, qm1, qms2)
  | 25 => (q1, qs2, q1)
  | 26 => (q1, qs2, qm1)
  | 27 => (q1, qms2, q1)
  | 28 => (q1, qms2, qm1)
  | 29 => (qs2, q1, q1)
  | 30 => (qs2, q1, qm1)
  | 31 => (qs2, qm1, q1)
  | 32 => (qs2, qm1, qm1)
  | _ => (q1, q0, q0)

def peres33Graph : KSGraph 33 where
  edges := [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 9), (0, 10), (0, 11), (0, 12),
    (1, 2), (1, 5), (1, 6), (1, 13), (1, 14), (1, 15), (1, 16), (2, 7),
    (2, 8), (2, 17), (2, 18), (2, 19), (2, 20), (3, 4), (3, 30), (3, 31),
    (4, 29), (4, 32), (5, 6), (5, 26), (5, 28), (6, 25), (6, 27), (7, 8),
    (7, 23), (7, 24), (8, 21), (8, 22), (9, 12), (9, 26), (9, 27), (10, 11),
    (10, 25), (10, 28), (11, 22), (11, 23), (12, 21), (12, 24), (13, 16), (13, 30),
    (13, 32), (14, 15), (14, 29), (14, 31), (15, 22), (15, 24), (16, 21), (16, 23),
    (17, 20), (17, 31), (17, 32), (18, 19), (18, 29), (18, 30), (19, 27), (19, 28),
    (20, 25), (20, 26), (21, 22), (23, 24), (25, 27), (26, 28), (29, 32), (30, 31)
]
  triangles := [
    (0, 1, 2), (0, 3, 4), (0, 9, 12), (0, 10, 11), (1, 5, 6),
    (1, 13, 16), (1, 14, 15), (2, 7, 8), (2, 17, 20), (2, 18, 19),
    (3, 30, 31), (4, 29, 32), (5, 26, 28), (6, 25, 27), (7, 23, 24),
    (8, 21, 22)
]

def peres33Refutation : RefutationTree 33 :=
  .branch 0
    (.propEdge 0 1 ( .propEdge 0 2 ( .propEdge 0 3 ( .propEdge 0 4 (
    .propEdge 0 9 ( .propEdge 0 10 ( .propEdge 0 11 ( .propEdge 0 12 (
    .branch 5
      (.propEdge 5 6 ( .propEdge 5 26 ( .propEdge 5 28 (
      .branch 7
        (.propEdge 7 8 ( .propEdge 7 23 ( .propEdge 7 24 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 30 ( .propEdge 13 32 ( .propTri 3 30 31 (
          .propEdge 31 14 ( .propEdge 31 17 ( .propTri 1 14 15 ( .propEdge 15 22 (
          .propTri 2 17 20 ( .propEdge 20 25 ( .propTri 4 32 29 ( .propEdge 29 18 (
          .propTri 2 18 19 ( .propEdge 19 27 ( .conflictTri 6 25 27)))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 21 ( .propTri 8 21 22 ( .propEdge 22 15 (
          .propTri 1 15 14 ( .propEdge 14 29 ( .propEdge 14 31 ( .propTri 3 31 30 (
          .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 27 ( .propTri 4 29 32 (
          .propEdge 32 17 ( .propTri 2 17 20 ( .propEdge 20 25 (
          .conflictTri 6 25 27))))))))))))))))))))
        (.propTri 2 7 8 ( .propEdge 8 21 ( .propEdge 8 22 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 30 ( .propEdge 13 32 ( .propTri 3 30 31 (
          .propEdge 31 14 ( .propEdge 31 17 ( .propTri 1 14 15 ( .propEdge 15 24 (
          .propTri 2 17 20 ( .propEdge 20 25 ( .propTri 4 32 29 ( .propEdge 29 18 (
          .propTri 2 18 19 ( .propEdge 19 27 ( .conflictTri 6 25 27)))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 23 ( .propTri 7 23 24 ( .propEdge 24 15 (
          .propTri 1 15 14 ( .propEdge 14 29 ( .propEdge 14 31 ( .propTri 3 31 30 (
          .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 27 ( .propTri 4 29 32 (
          .propEdge 32 17 ( .propTri 2 17 20 ( .propEdge 20 25 (
          .conflictTri 6 25 27))))))))))))))))))))))))
      (.propTri 1 5 6 ( .propEdge 6 25 ( .propEdge 6 27 (
      .branch 7
        (.propEdge 7 8 ( .propEdge 7 23 ( .propEdge 7 24 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 30 ( .propEdge 13 32 ( .propTri 3 30 31 (
          .propEdge 31 14 ( .propEdge 31 17 ( .propTri 1 14 15 ( .propEdge 15 22 (
          .propTri 2 17 20 ( .propEdge 20 26 ( .propTri 4 32 29 ( .propEdge 29 18 (
          .propTri 2 18 19 ( .propEdge 19 28 ( .conflictTri 5 26 28)))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 21 ( .propTri 8 21 22 ( .propEdge 22 15 (
          .propTri 1 15 14 ( .propEdge 14 29 ( .propEdge 14 31 ( .propTri 3 31 30 (
          .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 28 ( .propTri 4 29 32 (
          .propEdge 32 17 ( .propTri 2 17 20 ( .propEdge 20 26 (
          .conflictTri 5 26 28))))))))))))))))))))
        (.propTri 2 7 8 ( .propEdge 8 21 ( .propEdge 8 22 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 30 ( .propEdge 13 32 ( .propTri 3 30 31 (
          .propEdge 31 14 ( .propEdge 31 17 ( .propTri 1 14 15 ( .propEdge 15 24 (
          .propTri 2 17 20 ( .propEdge 20 26 ( .propTri 4 32 29 ( .propEdge 29 18 (
          .propTri 2 18 19 ( .propEdge 19 28 ( .conflictTri 5 26 28)))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 23 ( .propTri 7 23 24 ( .propEdge 24 15 (
          .propTri 1 15 14 ( .propEdge 14 29 ( .propEdge 14 31 ( .propTri 3 31 30 (
          .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 28 ( .propTri 4 29 32 (
          .propEdge 32 17 ( .propTri 2 17 20 ( .propEdge 20 26 (
          .conflictTri 5 26 28)))))))))))))))))))))))))))))))))
    (.branch 1
      (.propEdge 1 2 ( .propEdge 1 5 ( .propEdge 1 6 ( .propEdge 1 13 (
      .propEdge 1 14 ( .propEdge 1 15 ( .propEdge 1 16 (
      .branch 3
        (.propEdge 3 4 ( .propEdge 3 30 ( .propEdge 3 31 (
        .branch 7
          (.propEdge 7 8 ( .propEdge 7 23 ( .propEdge 7 24 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propEdge 9 27 ( .propTri 5 26 28 (
            .propEdge 28 10 ( .propEdge 28 19 ( .propTri 0 10 11 ( .propEdge 11 22 (
            .propTri 2 19 18 ( .propEdge 18 29 ( .propTri 4 29 32 ( .propEdge 32 17 (
            .propTri 2 17 20 ( .propEdge 20 25 ( .conflictTri 6 25 27)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propTri 8 21 22 ( .propEdge 22 11 (
            .propTri 0 11 10 ( .propEdge 10 25 ( .propEdge 10 28 ( .propTri 5 28 26 (
            .propEdge 26 20 ( .propTri 2 20 17 ( .propEdge 17 32 ( .propTri 4 32 29 (
            .propEdge 29 18 ( .propTri 2 18 19 ( .propEdge 19 27 (
            .conflictTri 6 25 27))))))))))))))))))))
          (.propTri 2 7 8 ( .propEdge 8 21 ( .propEdge 8 22 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propEdge 9 27 ( .propTri 5 26 28 (
            .propEdge 28 10 ( .propEdge 28 19 ( .propTri 0 10 11 ( .propEdge 11 23 (
            .propTri 2 19 18 ( .propEdge 18 29 ( .propTri 4 29 32 ( .propEdge 32 17 (
            .propTri 2 17 20 ( .propEdge 20 25 ( .conflictTri 6 25 27)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 24 ( .propTri 7 24 23 ( .propEdge 23 11 (
            .propTri 0 11 10 ( .propEdge 10 25 ( .propEdge 10 28 ( .propTri 5 28 26 (
            .propEdge 26 20 ( .propTri 2 20 17 ( .propEdge 17 32 ( .propTri 4 32 29 (
            .propEdge 29 18 ( .propTri 2 18 19 ( .propEdge 19 27 (
            .conflictTri 6 25 27))))))))))))))))))))))))
        (.propTri 0 3 4 ( .propEdge 4 29 ( .propEdge 4 32 (
        .branch 7
          (.propEdge 7 8 ( .propEdge 7 23 ( .propEdge 7 24 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propEdge 9 27 ( .propTri 5 26 28 (
            .propEdge 28 10 ( .propEdge 28 19 ( .propTri 0 10 11 ( .propEdge 11 22 (
            .propTri 2 19 18 ( .propEdge 18 30 ( .propTri 3 30 31 ( .propEdge 31 17 (
            .propTri 2 17 20 ( .propEdge 20 25 ( .conflictTri 6 25 27)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propTri 8 21 22 ( .propEdge 22 11 (
            .propTri 0 11 10 ( .propEdge 10 25 ( .propEdge 10 28 ( .propTri 5 28 26 (
            .propEdge 26 20 ( .propTri 2 20 17 ( .propEdge 17 31 ( .propTri 3 31 30 (
            .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 27 (
            .conflictTri 6 25 27))))))))))))))))))))
          (.propTri 2 7 8 ( .propEdge 8 21 ( .propEdge 8 22 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propEdge 9 27 ( .propTri 5 26 28 (
            .propEdge 28 10 ( .propEdge 28 19 ( .propTri 0 10 11 ( .propEdge 11 23 (
            .propTri 2 19 18 ( .propEdge 18 30 ( .propTri 3 30 31 ( .propEdge 31 17 (
            .propTri 2 17 20 ( .propEdge 20 25 ( .conflictTri 6 25 27)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 24 ( .propTri 7 24 23 ( .propEdge 23 11 (
            .propTri 0 11 10 ( .propEdge 10 25 ( .propEdge 10 28 ( .propTri 5 28 26 (
            .propEdge 26 20 ( .propTri 2 20 17 ( .propEdge 17 31 ( .propTri 3 31 30 (
            .propEdge 30 18 ( .propTri 2 18 19 ( .propEdge 19 27 (
            .conflictTri 6 25 27))))))))))))))))))))))))))))))))
      (.propTri 0 1 2 ( .propEdge 2 7 ( .propEdge 2 8 ( .propEdge 2 17 (
      .propEdge 2 18 ( .propEdge 2 19 ( .propEdge 2 20 (
      .branch 3
        (.propEdge 3 4 ( .propEdge 3 30 ( .propEdge 3 31 (
        .branch 5
          (.propEdge 5 6 ( .propEdge 5 26 ( .propEdge 5 28 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 27 ( .propTri 6 27 25 ( .propEdge 25 10 (
            .propTri 0 10 11 ( .propEdge 11 22 ( .propEdge 11 23 ( .propTri 7 23 24 (
            .propEdge 24 15 ( .propTri 1 15 14 ( .propEdge 14 29 ( .propTri 4 29 32 (
            .propEdge 32 13 ( .propTri 1 13 16 ( .propEdge 16 21 (
            .conflictTri 8 21 22))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propEdge 12 24 ( .propTri 7 24 23 (
            .propEdge 23 11 ( .propEdge 23 16 ( .propTri 0 11 10 ( .propEdge 10 25 (
            .propTri 1 16 13 ( .propEdge 13 32 ( .propTri 4 32 29 ( .propEdge 29 14 (
            .propTri 1 14 15 ( .propEdge 15 22 ( .conflictTri 8 21 22)))))))))))))))))))
          (.propTri 1 5 6 ( .propEdge 6 25 ( .propEdge 6 27 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propTri 5 26 28 ( .propEdge 28 10 (
            .propTri 0 10 11 ( .propEdge 11 22 ( .propEdge 11 23 ( .propTri 7 23 24 (
            .propEdge 24 15 ( .propTri 1 15 14 ( .propEdge 14 29 ( .propTri 4 29 32 (
            .propEdge 32 13 ( .propTri 1 13 16 ( .propEdge 16 21 (
            .conflictTri 8 21 22))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propEdge 12 24 ( .propTri 7 24 23 (
            .propEdge 23 11 ( .propEdge 23 16 ( .propTri 0 11 10 ( .propEdge 10 28 (
            .propTri 1 16 13 ( .propEdge 13 32 ( .propTri 4 32 29 ( .propEdge 29 14 (
            .propTri 1 14 15 ( .propEdge 15 22 ( .conflictTri 8 21 22)))))))))))))))))))))))
        (.propTri 0 3 4 ( .propEdge 4 29 ( .propEdge 4 32 (
        .branch 5
          (.propEdge 5 6 ( .propEdge 5 26 ( .propEdge 5 28 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 27 ( .propTri 6 27 25 ( .propEdge 25 10 (
            .propTri 0 10 11 ( .propEdge 11 22 ( .propEdge 11 23 ( .propTri 7 23 24 (
            .propEdge 24 15 ( .propTri 1 15 14 ( .propEdge 14 31 ( .propTri 3 31 30 (
            .propEdge 30 13 ( .propTri 1 13 16 ( .propEdge 16 21 (
            .conflictTri 8 21 22))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propEdge 12 24 ( .propTri 7 24 23 (
            .propEdge 23 11 ( .propEdge 23 16 ( .propTri 0 11 10 ( .propEdge 10 25 (
            .propTri 1 16 13 ( .propEdge 13 30 ( .propTri 3 30 31 ( .propEdge 31 14 (
            .propTri 1 14 15 ( .propEdge 15 22 ( .conflictTri 8 21 22)))))))))))))))))))
          (.propTri 1 5 6 ( .propEdge 6 25 ( .propEdge 6 27 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 26 ( .propTri 5 26 28 ( .propEdge 28 10 (
            .propTri 0 10 11 ( .propEdge 11 22 ( .propEdge 11 23 ( .propTri 7 23 24 (
            .propEdge 24 15 ( .propTri 1 15 14 ( .propEdge 14 31 ( .propTri 3 31 30 (
            .propEdge 30 13 ( .propTri 1 13 16 ( .propEdge 16 21 (
            .conflictTri 8 21 22))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 21 ( .propEdge 12 24 ( .propTri 7 24 23 (
            .propEdge 23 11 ( .propEdge 23 16 ( .propTri 0 11 10 ( .propEdge 10 28 (
            .propTri 1 16 13 ( .propEdge 13 30 ( .propTri 3 30 31 ( .propEdge 31 14 (
            .propTri 1 14 15 ( .propEdge 15 22 ( .conflictTri 8 21 22))))))))))))))))))))))))))))))))

/-- Real embedding of Peres 33 in `ℝ³` via `ℤ[√2] ↪ ℝ`. -/
noncomputable def peres33Real : Fin 33 → Fin 3 → ℝ :=
  fun i => vec3ToFin (QuadInt.toRealHom (d := 2) (by decide)) (peres33Vecs i)

lemma peres33_geom_ok : checkRealGeometry peres33Graph peres33Vecs = true := by decide

lemma peres33_ref_ok :
    verifyRefutation peres33Graph (fun _ => none) peres33Refutation = true := by decide

/-- **Theorem (Peres 33):** `peres33Real` is a 33-ray Kochen–Specker set in `ℝ³`. -/
theorem peres33_isKSSetReal : IsKSSetReal 33 peres33Real :=
  isKSSetReal_of_cert
    (QuadInt.toRealHom (d := 2) (by decide))
    (QuadInt.toRealHom_injective (d := 2) (by decide) irrational_sqrt_int_two)
    peres33Graph peres33Vecs peres33Refutation peres33_geom_ok peres33_ref_ok

/-! ## 3. Penrose 33 (Gould–Aravind) in `ℤ[i, √2]³ ↪ ℂ³` -/

private abbrev CQ2 := ComplexQuadInt 2
private def c0 : CQ2 := ⟨q0, q0⟩
private def c1 : CQ2 := ⟨q1, q0⟩
private def cm1 : CQ2 := ⟨qm1, q0⟩
private def ci : CQ2 := ⟨q0, q1⟩
private def cmi : CQ2 := ⟨q0, qm1⟩
private def cs2 : CQ2 := ⟨qs2, q0⟩
private def cms2 : CQ2 := ⟨qms2, q0⟩
private def cis2 : CQ2 := ⟨q0, qs2⟩
private def cmis2 : CQ2 := ⟨q0, qms2⟩

def penrose33Vecs : Fin 33 → Vec3 CQ2 := fun i =>
  match i.val with
  | 0 => (c1, c0, c0)
  | 1 => (c0, c1, c0)
  | 2 => (c0, c0, c1)
  | 3 => (c0, c1, c1)
  | 4 => (c0, c1, cm1)
  | 5 => (c1, ci, c0)
  | 6 => (c1, cmi, c0)
  | 7 => (c1, c0, ci)
  | 8 => (c1, c0, cmi)
  | 9 => (c0, cs2, ci)
  | 10 => (c0, cs2, cmi)
  | 11 => (c0, c1, cis2)
  | 12 => (c0, c1, cmis2)
  | 13 => (cs2, c0, c1)
  | 14 => (cs2, c0, cm1)
  | 15 => (c1, c0, cs2)
  | 16 => (c1, c0, cms2)
  | 17 => (c1, cs2, c0)
  | 18 => (c1, cms2, c0)
  | 19 => (cs2, c1, c0)
  | 20 => (cs2, cm1, c0)
  | 21 => (c1, ci, cs2)
  | 22 => (c1, ci, cms2)
  | 23 => (c1, cmi, cs2)
  | 24 => (c1, cmi, cms2)
  | 25 => (cs2, c1, c1)
  | 26 => (cs2, c1, cm1)
  | 27 => (cs2, cm1, c1)
  | 28 => (cs2, cm1, cm1)
  | 29 => (c1, cs2, ci)
  | 30 => (c1, cs2, cmi)
  | 31 => (c1, cms2, ci)
  | 32 => (c1, cms2, cmi)
  | _ => (c1, c0, c0)

def penrose33Graph : KSGraph 33 where
  edges := [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 9), (0, 10), (0, 11), (0, 12),
    (1, 2), (1, 7), (1, 8), (1, 13), (1, 14), (1, 15), (1, 16), (2, 5),
    (2, 6), (2, 17), (2, 18), (2, 19), (2, 20), (3, 4), (3, 26), (3, 27),
    (4, 25), (4, 28), (5, 6), (5, 23), (5, 24), (6, 21), (6, 22), (7, 8),
    (7, 30), (7, 32), (8, 29), (8, 31), (9, 12), (9, 21), (9, 24), (10, 11),
    (10, 22), (10, 23), (11, 30), (11, 31), (12, 29), (12, 32), (13, 16), (13, 22),
    (13, 24), (14, 15), (14, 21), (14, 23), (15, 26), (15, 28), (16, 25), (16, 27),
    (17, 20), (17, 27), (17, 28), (18, 19), (18, 25), (18, 26), (19, 31), (19, 32),
    (20, 29), (20, 30), (21, 22), (23, 24), (25, 28), (26, 27), (29, 31), (30, 32)
]
  triangles := [
    (0, 1, 2), (0, 3, 4), (0, 9, 12), (0, 10, 11), (1, 7, 8),
    (1, 13, 16), (1, 14, 15), (2, 5, 6), (2, 17, 20), (2, 18, 19),
    (3, 26, 27), (4, 25, 28), (5, 23, 24), (6, 21, 22), (7, 30, 32),
    (8, 29, 31)
]

def penrose33Refutation : RefutationTree 33 :=
  .branch 0
    (.propEdge 0 1 ( .propEdge 0 2 ( .propEdge 0 3 ( .propEdge 0 4 (
    .propEdge 0 9 ( .propEdge 0 10 ( .propEdge 0 11 ( .propEdge 0 12 (
    .branch 5
      (.propEdge 5 6 ( .propEdge 5 23 ( .propEdge 5 24 (
      .branch 7
        (.propEdge 7 8 ( .propEdge 7 30 ( .propEdge 7 32 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 22 ( .propTri 6 22 21 ( .propEdge 21 14 (
          .propTri 1 14 15 ( .propEdge 15 26 ( .propEdge 15 28 ( .propTri 3 26 27 (
          .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 29 ( .propTri 4 28 25 (
          .propEdge 25 18 ( .propTri 2 18 19 ( .propEdge 19 31 (
          .conflictTri 8 29 31))))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 25 ( .propEdge 16 27 ( .propTri 3 27 26 (
          .propEdge 26 15 ( .propEdge 26 18 ( .propTri 1 15 14 ( .propEdge 14 21 (
          .propTri 2 18 19 ( .propEdge 19 31 ( .propTri 4 25 28 ( .propEdge 28 17 (
          .propTri 2 17 20 ( .propEdge 20 29 ( .conflictTri 8 29 31)))))))))))))))))))
        (.propTri 1 7 8 ( .propEdge 8 29 ( .propEdge 8 31 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 22 ( .propTri 6 22 21 ( .propEdge 21 14 (
          .propTri 1 14 15 ( .propEdge 15 26 ( .propEdge 15 28 ( .propTri 3 26 27 (
          .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 30 ( .propTri 4 28 25 (
          .propEdge 25 18 ( .propTri 2 18 19 ( .propEdge 19 32 (
          .conflictTri 7 30 32))))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 25 ( .propEdge 16 27 ( .propTri 3 27 26 (
          .propEdge 26 15 ( .propEdge 26 18 ( .propTri 1 15 14 ( .propEdge 14 21 (
          .propTri 2 18 19 ( .propEdge 19 32 ( .propTri 4 25 28 ( .propEdge 28 17 (
          .propTri 2 17 20 ( .propEdge 20 30 ( .conflictTri 7 30 32)))))))))))))))))))))))
      (.propTri 2 5 6 ( .propEdge 6 21 ( .propEdge 6 22 (
      .branch 7
        (.propEdge 7 8 ( .propEdge 7 30 ( .propEdge 7 32 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 24 ( .propTri 5 24 23 ( .propEdge 23 14 (
          .propTri 1 14 15 ( .propEdge 15 26 ( .propEdge 15 28 ( .propTri 3 26 27 (
          .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 29 ( .propTri 4 28 25 (
          .propEdge 25 18 ( .propTri 2 18 19 ( .propEdge 19 31 (
          .conflictTri 8 29 31))))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 25 ( .propEdge 16 27 ( .propTri 3 27 26 (
          .propEdge 26 15 ( .propEdge 26 18 ( .propTri 1 15 14 ( .propEdge 14 23 (
          .propTri 2 18 19 ( .propEdge 19 31 ( .propTri 4 25 28 ( .propEdge 28 17 (
          .propTri 2 17 20 ( .propEdge 20 29 ( .conflictTri 8 29 31)))))))))))))))))))
        (.propTri 1 7 8 ( .propEdge 8 29 ( .propEdge 8 31 (
        .branch 13
          (.propEdge 13 16 ( .propEdge 13 24 ( .propTri 5 24 23 ( .propEdge 23 14 (
          .propTri 1 14 15 ( .propEdge 15 26 ( .propEdge 15 28 ( .propTri 3 26 27 (
          .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 30 ( .propTri 4 28 25 (
          .propEdge 25 18 ( .propTri 2 18 19 ( .propEdge 19 32 (
          .conflictTri 7 30 32))))))))))))))))
          (.propTri 1 13 16 ( .propEdge 16 25 ( .propEdge 16 27 ( .propTri 3 27 26 (
          .propEdge 26 15 ( .propEdge 26 18 ( .propTri 1 15 14 ( .propEdge 14 23 (
          .propTri 2 18 19 ( .propEdge 19 32 ( .propTri 4 25 28 ( .propEdge 28 17 (
          .propTri 2 17 20 ( .propEdge 20 30 ( .conflictTri 7 30 32))))))))))))))))))))))))))))))))
    (.branch 1
      (.propEdge 1 2 ( .propEdge 1 7 ( .propEdge 1 8 ( .propEdge 1 13 (
      .propEdge 1 14 ( .propEdge 1 15 ( .propEdge 1 16 (
      .branch 3
        (.propEdge 3 4 ( .propEdge 3 26 ( .propEdge 3 27 (
        .branch 5
          (.propEdge 5 6 ( .propEdge 5 23 ( .propEdge 5 24 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propTri 6 21 22 ( .propEdge 22 10 (
            .propTri 0 10 11 ( .propEdge 11 30 ( .propEdge 11 31 ( .propTri 7 30 32 (
            .propEdge 32 19 ( .propTri 2 19 18 ( .propEdge 18 25 ( .propTri 4 25 28 (
            .propEdge 28 17 ( .propTri 2 17 20 ( .propEdge 20 29 (
            .conflictTri 8 29 31))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propEdge 12 32 ( .propTri 7 32 30 (
            .propEdge 30 11 ( .propEdge 30 20 ( .propTri 0 11 10 ( .propEdge 10 22 (
            .propTri 2 20 17 ( .propEdge 17 28 ( .propTri 4 28 25 ( .propEdge 25 18 (
            .propTri 2 18 19 ( .propEdge 19 31 ( .conflictTri 8 29 31)))))))))))))))))))
          (.propTri 2 5 6 ( .propEdge 6 21 ( .propEdge 6 22 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 24 ( .propTri 5 24 23 ( .propEdge 23 10 (
            .propTri 0 10 11 ( .propEdge 11 30 ( .propEdge 11 31 ( .propTri 7 30 32 (
            .propEdge 32 19 ( .propTri 2 19 18 ( .propEdge 18 25 ( .propTri 4 25 28 (
            .propEdge 28 17 ( .propTri 2 17 20 ( .propEdge 20 29 (
            .conflictTri 8 29 31))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propEdge 12 32 ( .propTri 7 32 30 (
            .propEdge 30 11 ( .propEdge 30 20 ( .propTri 0 11 10 ( .propEdge 10 23 (
            .propTri 2 20 17 ( .propEdge 17 28 ( .propTri 4 28 25 ( .propEdge 25 18 (
            .propTri 2 18 19 ( .propEdge 19 31 ( .conflictTri 8 29 31)))))))))))))))))))))))
        (.propTri 0 3 4 ( .propEdge 4 25 ( .propEdge 4 28 (
        .branch 5
          (.propEdge 5 6 ( .propEdge 5 23 ( .propEdge 5 24 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propTri 6 21 22 ( .propEdge 22 10 (
            .propTri 0 10 11 ( .propEdge 11 30 ( .propEdge 11 31 ( .propTri 7 30 32 (
            .propEdge 32 19 ( .propTri 2 19 18 ( .propEdge 18 26 ( .propTri 3 26 27 (
            .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 29 (
            .conflictTri 8 29 31))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propEdge 12 32 ( .propTri 7 32 30 (
            .propEdge 30 11 ( .propEdge 30 20 ( .propTri 0 11 10 ( .propEdge 10 22 (
            .propTri 2 20 17 ( .propEdge 17 27 ( .propTri 3 27 26 ( .propEdge 26 18 (
            .propTri 2 18 19 ( .propEdge 19 31 ( .conflictTri 8 29 31)))))))))))))))))))
          (.propTri 2 5 6 ( .propEdge 6 21 ( .propEdge 6 22 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 24 ( .propTri 5 24 23 ( .propEdge 23 10 (
            .propTri 0 10 11 ( .propEdge 11 30 ( .propEdge 11 31 ( .propTri 7 30 32 (
            .propEdge 32 19 ( .propTri 2 19 18 ( .propEdge 18 26 ( .propTri 3 26 27 (
            .propEdge 27 17 ( .propTri 2 17 20 ( .propEdge 20 29 (
            .conflictTri 8 29 31))))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propEdge 12 32 ( .propTri 7 32 30 (
            .propEdge 30 11 ( .propEdge 30 20 ( .propTri 0 11 10 ( .propEdge 10 23 (
            .propTri 2 20 17 ( .propEdge 17 27 ( .propTri 3 27 26 ( .propEdge 26 18 (
            .propTri 2 18 19 ( .propEdge 19 31 ( .conflictTri 8 29 31)))))))))))))))))))))))))))))))
      (.propTri 0 1 2 ( .propEdge 2 5 ( .propEdge 2 6 ( .propEdge 2 17 (
      .propEdge 2 18 ( .propEdge 2 19 ( .propEdge 2 20 (
      .branch 3
        (.propEdge 3 4 ( .propEdge 3 26 ( .propEdge 3 27 (
        .branch 7
          (.propEdge 7 8 ( .propEdge 7 30 ( .propEdge 7 32 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propEdge 9 24 ( .propTri 5 24 23 (
            .propEdge 23 10 ( .propEdge 23 14 ( .propTri 0 10 11 ( .propEdge 11 31 (
            .propTri 1 14 15 ( .propEdge 15 28 ( .propTri 4 28 25 ( .propEdge 25 16 (
            .propTri 1 16 13 ( .propEdge 13 22 ( .conflictTri 6 21 22)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propTri 8 29 31 ( .propEdge 31 11 (
            .propTri 0 11 10 ( .propEdge 10 22 ( .propEdge 10 23 ( .propTri 5 23 24 (
            .propEdge 24 13 ( .propTri 1 13 16 ( .propEdge 16 25 ( .propTri 4 25 28 (
            .propEdge 28 15 ( .propTri 1 15 14 ( .propEdge 14 21 (
            .conflictTri 6 21 22))))))))))))))))))))
          (.propTri 1 7 8 ( .propEdge 8 29 ( .propEdge 8 31 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propEdge 9 24 ( .propTri 5 24 23 (
            .propEdge 23 10 ( .propEdge 23 14 ( .propTri 0 10 11 ( .propEdge 11 30 (
            .propTri 1 14 15 ( .propEdge 15 28 ( .propTri 4 28 25 ( .propEdge 25 16 (
            .propTri 1 16 13 ( .propEdge 13 22 ( .conflictTri 6 21 22)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 32 ( .propTri 7 32 30 ( .propEdge 30 11 (
            .propTri 0 11 10 ( .propEdge 10 22 ( .propEdge 10 23 ( .propTri 5 23 24 (
            .propEdge 24 13 ( .propTri 1 13 16 ( .propEdge 16 25 ( .propTri 4 25 28 (
            .propEdge 28 15 ( .propTri 1 15 14 ( .propEdge 14 21 (
            .conflictTri 6 21 22))))))))))))))))))))))))
        (.propTri 0 3 4 ( .propEdge 4 25 ( .propEdge 4 28 (
        .branch 7
          (.propEdge 7 8 ( .propEdge 7 30 ( .propEdge 7 32 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propEdge 9 24 ( .propTri 5 24 23 (
            .propEdge 23 10 ( .propEdge 23 14 ( .propTri 0 10 11 ( .propEdge 11 31 (
            .propTri 1 14 15 ( .propEdge 15 26 ( .propTri 3 26 27 ( .propEdge 27 16 (
            .propTri 1 16 13 ( .propEdge 13 22 ( .conflictTri 6 21 22)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 29 ( .propTri 8 29 31 ( .propEdge 31 11 (
            .propTri 0 11 10 ( .propEdge 10 22 ( .propEdge 10 23 ( .propTri 5 23 24 (
            .propEdge 24 13 ( .propTri 1 13 16 ( .propEdge 16 27 ( .propTri 3 27 26 (
            .propEdge 26 15 ( .propTri 1 15 14 ( .propEdge 14 21 (
            .conflictTri 6 21 22))))))))))))))))))))
          (.propTri 1 7 8 ( .propEdge 8 29 ( .propEdge 8 31 (
          .branch 9
            (.propEdge 9 12 ( .propEdge 9 21 ( .propEdge 9 24 ( .propTri 5 24 23 (
            .propEdge 23 10 ( .propEdge 23 14 ( .propTri 0 10 11 ( .propEdge 11 30 (
            .propTri 1 14 15 ( .propEdge 15 26 ( .propTri 3 26 27 ( .propEdge 27 16 (
            .propTri 1 16 13 ( .propEdge 13 22 ( .conflictTri 6 21 22)))))))))))))))
            (.propTri 0 9 12 ( .propEdge 12 32 ( .propTri 7 32 30 ( .propEdge 30 11 (
            .propTri 0 11 10 ( .propEdge 10 22 ( .propEdge 10 23 ( .propTri 5 23 24 (
            .propEdge 24 13 ( .propTri 1 13 16 ( .propEdge 16 27 ( .propTri 3 27 26 (
            .propEdge 26 15 ( .propTri 1 15 14 ( .propEdge 14 21 (
            .conflictTri 6 21 22)))))))))))))))))))))))))))))))))

/-- Complex embedding of Penrose 33 in `ℂ³` via `ℤ[i, √2] ↪ ℂ`. -/
noncomputable def penrose33Complex : Fin 33 → Fin 3 → ℂ :=
  fun i => vec3ToFin (ComplexQuadInt.toComplexHom (d := 2) (by decide)) (penrose33Vecs i)

lemma penrose33_geom_ok :
    checkComplexGeometry ComplexQuadInt.conj penrose33Graph penrose33Vecs = true := by decide

lemma penrose33_ref_ok :
    verifyRefutation penrose33Graph (fun _ => none) penrose33Refutation = true := by decide

/-- **Theorem (Penrose 33):** `penrose33Complex` is a 33-ray complex Kochen–Specker set in `ℂ³`. -/
theorem penrose33_isKSSetComplex : IsKSSetComplex 33 penrose33Complex :=
  isKSSetComplex_of_cert
    ComplexQuadInt.conj
    (ComplexQuadInt.toComplexHom (d := 2) (by decide))
    (ComplexQuadInt.toComplexHom_injective (d := 2) (by decide) irrational_sqrt_int_two)
    (fun x => ComplexQuadInt.toComplex_conj x)
    penrose33Graph penrose33Vecs penrose33Refutation penrose33_geom_ok penrose33_ref_ok

/-- **Essential Complexity Witness (Bargmann Invariant):**
    The triple `(0, 5, 17)` of Penrose 33 has non-real Bargmann invariant `1 - i√2`,
    proving Penrose 33 is unitarily inequivalent to any real ray set in `ℝ³`. -/
theorem penrose33_bargmann_im_ne_zero :
    (bargmann3 (penrose33Complex 0) (penrose33Complex 5) (penrose33Complex 17)).im ≠ 0 := by
  have him :
      (bargmann3 (penrose33Complex 0) (penrose33Complex 5) (penrose33Complex 17)).im =
        -Real.sqrt (2 : ℝ) := by
    simp only [bargmann3, complexDot, penrose33Complex, vec3ToFin, penrose33Vecs,
      ComplexQuadInt.toComplexHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ComplexQuadInt.toComplex, QuadInt.toReal, c0, c1, ci, cs2, q0, q1, qs2]
    norm_num [Complex.mul_im, Complex.mul_re]
  rw [him]
  have hpos : (0 : ℝ) < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith

end KS31.Benchmarks
