import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory

 theorem integral_weighted_sq_cauchy (w f : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hIw : Integrable w) (hIf : Integrable (fun x ↦ w x * f x))
    (hIf₂ : Integrable (fun x ↦ w x * f x ^ 2)) :
    (∫ x : ℝ, w x * f x) ^ 2 ≤ (∫ x : ℝ, w x) * (∫ x : ℝ, w x * f x ^ 2) := by
  by_cases hz : (∫ x : ℝ, w x) = 0
  · have hwae := (integral_eq_zero_iff_of_nonneg hw hIw).mp hz
    have hfz : (∫ x : ℝ, w x * f x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hwae] with x hx
      simp only [Pi.zero_apply] at hx
      change w x * f x = 0
      rw [hx, zero_mul]
    simp only [hz, hfz, zero_pow (by omega : 2 ≠ 0), zero_mul, le_refl]
  · have hW : 0 < (∫ x : ℝ, w x) := lt_of_le_of_ne (integral_nonneg hw) (Ne.symm hz)
    let F := ∫ x : ℝ, w x * f x
    let W := ∫ x : ℝ, w x
    let G := ∫ x : ℝ, w x * f x ^ 2
    let k := F / W
    have hvar : 0 ≤ ∫ x : ℝ, w x * (f x - k) ^ 2 := integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
    have he : (fun x : ℝ ↦ w x * (f x - k) ^ 2) =
        fun x : ℝ ↦ (w x * f x ^ 2 - (2 * k) * (w x * f x)) + k ^ 2 * w x := by
      funext x
      ring
    have had := integral_add (hIf₂.sub (hIf.const_mul (2 * k))) (hIw.const_mul (k ^ 2))
    have hsub := integral_sub hIf₂ (hIf.const_mul (2 * k))
    simp only [Pi.add_apply, Pi.sub_apply] at had hsub
    rw [he, had, hsub, integral_const_mul, integral_const_mul] at hvar
    change 0 ≤ G - 2 * k * F + k ^ 2 * W at hvar
    have halg : G - 2 * k * F + k ^ 2 * W = G - F ^ 2 / W := by
      dsimp only [k]
      field_simp [show W ≠ 0 from hz]
      <;> ring
    rw [halg] at hvar
    have hdiv : F ^ 2 / W ≤ G := by linarith only [hvar]
    have hmul := (div_le_iff₀ hW).mp hdiv
    change F ^ 2 ≤ W * G
    simpa only [mul_comm] using hmul

end

end Erdos287.PairPrimeMoment
