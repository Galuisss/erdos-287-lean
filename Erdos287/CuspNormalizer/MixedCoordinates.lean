module

public import Erdos287.CuspNormalizer.Conjugation

/-! Integral coordinates of the actual mixed cusp coset Γ₀(uv)σ. -/

@[expose] public section

namespace Erdos287.CuspNormalizer.Data

open scoped MatrixGroups

variable {u v : ℕ}

/-- Multiplying two normalized cusp data cancels the square-root scale. -/
def relativeMatrix (w r : Data u v) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.d * r.a - (v : ℤ) * w.c * r.b,
      -w.b * r.a + w.a * r.b;
      (u : ℤ) * v * (w.d * r.c - w.c * r.d),
      (u : ℤ) * w.a * r.d - (v : ℤ) * w.b * r.c]

lemma det_relativeMatrix (w r : Data u v) : (relativeMatrix w r).det = 1 := by
  calc
    _ = ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) *
        ((u : ℤ) * r.a * r.d - (v : ℤ) * r.b * r.c) := by
      simp only [relativeMatrix, Matrix.det_fin_two_of]
      ring
    _ = 1 := by rw [w.bezout, r.bezout]; norm_num

def relativeElement (w r : Data u v) : SL(2, ℤ) :=
  ⟨relativeMatrix w r, det_relativeMatrix w r⟩

lemma relativeElement_mem_Gamma0 (w r : Data u v) :
    relativeElement w r ∈ CongruenceSubgroup.Gamma0 (u * v) := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨w.d * r.c - w.c * r.d, ?_⟩
  simp [relativeElement, relativeMatrix, Nat.cast_mul]

lemma relativeMatrix_mul (w r : Data u v) :
    relativeMatrix w r * w.integralMatrix = r.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativeMatrix, integralMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (u : ℤ) * r.a * w.bezout
  · linear_combination r.b * w.bezout
  · linear_combination (u : ℤ) * v * r.c * w.bezout
  · linear_combination (u : ℤ) * r.d * w.bezout

lemma realEmbedding_relativeElement_mul (w r : Data u v) (hu : 0 < u) :
    realEmbedding (relativeElement w r) * w.element hu = r.element hu := by
  apply Subtype.ext
  change (relativeMatrix w r).map (Int.castRingHom ℝ) * w.matrix = r.matrix
  rw [matrix, matrix, Matrix.mul_smul]
  congr 1
  simpa only [map_mul, RingHom.mapMatrix_apply] using
    congrArg ((Int.castRingHom ℝ).mapMatrix) (relativeMatrix_mul w r)

/-- Actual left Γ₀ multiplication in the integral mixed-cusp coordinates. -/
def leftMultiply (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) : Data u v where
  a := x * w.a + (v : ℤ) * y * w.c
  b := x * w.b + (u : ℤ) * y * w.d
  c := (u : ℤ) * k * w.a + t * w.c
  d := (v : ℤ) * k * w.b + t * w.d
  bezout := by
    calc
      _ = (x * t - y * ((u : ℤ) * v * k)) *
          ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) := by ring
      _ = 1 := by rw [hdet, w.bezout]; norm_num

lemma integralMatrix_leftMultiply (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) :
    (w.leftMultiply x y k t hdet).integralMatrix =
      !![x, y; (u : ℤ) * v * k, t] * w.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralMatrix, leftMultiply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma exists_mixedCoordinates (w : Data u v) (hu : 0 < u) (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 (u * v)) :
    ∃ r : Data u v, realEmbedding g * w.element hu = r.element hu := by
  have hdiv : ((u * v : ℕ) : ℤ) ∣ g 1 0 := by
    simpa only [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] using hg
  obtain ⟨k, hk⟩ := hdiv
  have hk' : g 1 0 = (u : ℤ) * v * k := by simpa only [Nat.cast_mul] using hk
  have hdet : g 0 0 * g 1 1 - g 0 1 * ((u : ℤ) * v * k) = 1 := by
    simpa only [Matrix.det_fin_two, hk'] using g.property
  refine ⟨w.leftMultiply (g 0 0) (g 0 1) k (g 1 1) hdet, ?_⟩
  apply Subtype.ext
  change g.val.map (Int.castRingHom ℝ) * w.matrix =
    (w.leftMultiply (g 0 0) (g 0 1) k (g 1 1) hdet).matrix
  rw [matrix, matrix, Matrix.mul_smul, integralMatrix_leftMultiply]
  congr 1
  rw [Matrix.map_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hk']

/-- The concrete normalized data are exactly the genuine mixed cusp coset. -/
theorem mem_mixedCuspCoset_iff (w : Data u v) (hu : 0 < u) (g : SL(2, ℝ)) :
    (∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 (u * v) ∧
      g = realEmbedding γ * w.element hu) ↔ ∃ r : Data u v, g = r.element hu := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact exists_mixedCoordinates w hu γ hγ
  · rintro ⟨r, rfl⟩
    exact ⟨relativeElement w r, relativeElement_mem_Gamma0 w r,
      (realEmbedding_relativeElement_mul w r hu).symm⟩

end Erdos287.CuspNormalizer.Data
