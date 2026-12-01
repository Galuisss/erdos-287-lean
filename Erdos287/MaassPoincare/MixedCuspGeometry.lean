module

public import Erdos287.MaassPoincare.MixedCuspPhase

/-! Exact Bruhat geometry for the genuine mixed normalized cusp rows. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer Matrix MeasureTheory
open scoped MatrixGroups

lemma real_specialLinear_factorization (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0) :
    g = realTranslation (g 0 0 / g 1 0) * scaledInversion (g 1 0) hc *
      realTranslation (g 1 1 / g 1 0) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  apply Subtype.ext
  change g.val = ((!![1, g 0 0 / g 1 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![0, -(g 1 0)⁻¹; g 1 0, 0]) * !![1, g 1 1 / g 1 0; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  all_goals field_simp [hc]
  all_goals linear_combination -hdet

lemma mixed_element_bottomLeft {u v : ℕ} (r : Data u v) (hu : 0 < u) :
    r.element hu 1 0 = Real.sqrt (u : ℝ) * ((v : ℝ) * r.c) := by
  have hs : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg u : (0 : ℝ) ≤ u)
  change (Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ) = _
  push_cast
  field_simp [hs]
  linear_combination -((v : ℝ) * (r.c : ℝ)) * hsq

lemma mixed_element_ratios {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) :
    r.element hu 0 0 / r.element hu 1 0 = (r.a : ℝ) / ((v : ℝ) * r.c) ∧
      r.element hu 1 1 / r.element hu 1 0 = (r.d : ℝ) / ((v : ℝ) * r.c) := by
  have hs : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne'
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  constructor
  · change ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * r.a : ℤ) : ℝ)) /
      ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ)) = _
    push_cast
    field_simp [hs, hu0, hq]
  · change ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * r.d : ℤ) : ℝ)) /
      ((Real.sqrt (u : ℝ))⁻¹ * (((u : ℤ) * v * r.c : ℤ) : ℝ)) = _
    push_cast
    field_simp [hs, hu0, hq]

lemma mixed_element_factorization {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) :
    r.element hu = realTranslation ((r.a : ℝ) / ((v : ℝ) * r.c)) *
      scaledInversion (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
        (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) *
      realTranslation ((r.d : ℝ) / ((v : ℝ) * r.c)) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := real_specialLinear_factorization (r.element hu) hc
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

/-- The actual mixed matrix has the same universal geometric kernel, at modulus `√u·v·c`. -/
lemma mixed_seed_fourier_factorization {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy
            (x + (r.d : ℝ) / ((v : ℝ) * r.c)) := by
  rw [mixed_element_factorization r hu hq, mul_smul, mul_smul, realTranslation_smul,
    realTranslation_smul, seed_realTranslate, ← horocyclePoint_add]
  unfold geometricFourierKernel
  rw [phase_add]
  have hh := phase_neg_mul m ((r.d : ℝ) / ((v : ℝ) * r.c))
  linear_combination -(phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) *
    seed n φ (scaledInversion (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
      (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) •
        horocyclePoint (x + (r.d : ℝ) / ((v : ℝ) * r.c)) y hy) * phase (-m) x) * hh

lemma integral_mixed_seed_fourier {u v : ℕ} (r : Data u v) (hu : 0 < u)
    (hq : (v : ℝ) * r.c ≠ 0) (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, seed n φ (r.element hu • horocyclePoint x y hy) * phase (-m) x) =
      (phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) * phase m ((r.d : ℝ) / ((v : ℝ) * r.c))) *
        ∫ t : ℝ, geometricFourierKernel n m φ (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c))
          (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq) hy t := by
  simp_rw [mixed_seed_fourier_factorization r hu hq n m φ hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end
end Erdos287.MaassPoincare
