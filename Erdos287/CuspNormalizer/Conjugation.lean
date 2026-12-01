module

public import Erdos287.CuspNormalizer.Matrix

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

/-- The canonical embedding of the modular group into the real special linear group. -/
def realEmbedding : SL(2, ℤ) →* SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- The actual real congruence subgroup. -/
def realGamma0 (N : ℕ) : Subgroup SL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map realEmbedding

namespace Data

variable {u v : ℕ}

/-- Integral entries of the conjugated matrix, with lower left entry visibly divisible by `uv`. -/
def conjugateMatrix (w : Data u v) (x y k t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.a * w.d * x + (u : ℤ) * v * w.b * w.d * k -
        (u : ℤ) * v * w.a * w.c * y - (v : ℤ) * w.b * w.c * t,
      -w.a * w.b * x - (v : ℤ) * w.b ^ 2 * k +
        (u : ℤ) * w.a ^ 2 * y + w.a * w.b * t;
      (u : ℤ) * v * (w.c * w.d * x + (u : ℤ) * w.d ^ 2 * k -
        (v : ℤ) * w.c ^ 2 * y - w.c * w.d * t),
      -(v : ℤ) * w.b * w.c * x - (u : ℤ) * v * w.b * w.d * k +
        (u : ℤ) * v * w.a * w.c * y + (u : ℤ) * w.a * w.d * t]

theorem det_conjugateMatrix (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) :
    (w.conjugateMatrix x y k t).det = 1 := by
  calc
    _ = ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) ^ 2 *
        (x * t - y * ((u : ℤ) * v * k)) := by
      simp only [conjugateMatrix, Matrix.det_fin_two_of]
      ring
    _ = 1 := by rw [w.bezout, hdet]; norm_num

/-- The explicit conjugate intertwines the integral matrices. -/
theorem integralMatrix_mul (w : Data u v) (x y k t : ℤ) :
    w.integralMatrix * !![x, y; (u : ℤ) * v * k, t] =
      w.conjugateMatrix x y k t * w.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralMatrix, conjugateMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((u : ℤ) * w.a * x + w.b * ((u : ℤ) * v * k)) * w.bezout
  · linear_combination -((u : ℤ) * w.a * y + w.b * t) * w.bezout
  · linear_combination -((u : ℤ) * v * w.c * x + (u : ℤ) * w.d * ((u : ℤ) * v * k)) * w.bezout
  · linear_combination -((u : ℤ) * v * w.c * y + (u : ℤ) * w.d * t) * w.bezout

/-- Conjugating a genuine modular matrix produces a genuine matrix of the same level. -/
theorem conjugate_exists (w : Data u v) (hu : 0 < u) (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 (u * v)) :
    ∃ δ : SL(2, ℤ), δ ∈ CongruenceSubgroup.Gamma0 (u * v) ∧
      w.element hu * realEmbedding g * (w.element hu)⁻¹ = realEmbedding δ := by
  have hdiv : ((u * v : ℕ) : ℤ) ∣ g 1 0 := by
    simpa only [CongruenceSubgroup.Gamma0_mem,
      ZMod.intCast_zmod_eq_zero_iff_dvd] using hg
  obtain ⟨k, hk⟩ := hdiv
  have hk' : g 1 0 = (u : ℤ) * v * k := by simpa only [Nat.cast_mul] using hk
  have hdet : g 0 0 * g 1 1 - g 0 1 * ((u : ℤ) * v * k) = 1 := by
    simpa only [Matrix.det_fin_two, hk'] using g.property
  let δ : SL(2, ℤ) := ⟨w.conjugateMatrix (g 0 0) (g 0 1) k (g 1 1),
    w.det_conjugateMatrix _ _ _ _ hdet⟩
  refine ⟨δ, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨w.c * w.d * g 0 0 + (u : ℤ) * w.d ^ 2 * k -
      (v : ℤ) * w.c ^ 2 * g 0 1 - w.c * w.d * g 1 1, ?_⟩
    simp [δ, conjugateMatrix, Nat.cast_mul]
  · have hgm : (g : Matrix (Fin 2) (Fin 2) ℤ) =
        !![g 0 0, g 0 1; (u : ℤ) * v * k, g 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hk']
    have hi : w.integralMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * w.integralMatrix := by
      calc
        _ = w.integralMatrix * !![g 0 0, g 0 1; (u : ℤ) * v * k, g 1 1] :=
          congrArg (w.integralMatrix * ·) hgm
        _ = _ := w.integralMatrix_mul (g 0 0) (g 0 1) k (g 1 1)
    have hiR : w.integralMatrix.map (Int.castRingHom ℝ) *
        (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        w.integralMatrix.map (Int.castRingHom ℝ) := by
      simpa only [map_mul, RingHom.mapMatrix_apply] using
        congrArg ((Int.castRingHom ℝ).mapMatrix) hi
    have hs : w.element hu * realEmbedding g = realEmbedding δ * w.element hu := by
      apply Subtype.ext
      change w.matrix * (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) * w.matrix
      rw [matrix, Matrix.smul_mul, Matrix.mul_smul, hiR]
    rw [hs, mul_assoc, mul_inv_cancel, mul_one]

/-- Every Atkin–Lehner datum normalizes the actual real congruence subgroup. -/
theorem element_mem_normalizer (w : Data u v) (hu : 0 < u) :
    w.element hu ∈ Subgroup.normalizer (realGamma0 (u * v)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ, heq⟩ := w.conjugate_exists hu γ hγ
    exact ⟨δ, hδ, heq.symm⟩
  · intro hg
    obtain ⟨γ, hγ, hγeq⟩ := hg
    obtain ⟨δ, hδ, heq⟩ := w.inverse.conjugate_exists hu γ hγ
    refine ⟨δ, hδ, ?_⟩
    rw [element_inverse, hγeq] at heq
    simpa [mul_assoc] using heq.symm

end Data

end Erdos287.CuspNormalizer
