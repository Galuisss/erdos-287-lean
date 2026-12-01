import Erdos287.RootDistributionReduction.RootPrefixAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finiteAbelTransform_norm_le (L R : ℕ) (hLR : L ≤ R) (hlogL : 1 ≤ Real.log L)
    (F : ℕ → ℂ) (E : ℝ) (hF : ∀ t ∈ Icc L R, ‖F t‖ ≤ E) :
    ‖finiteAbelTransform L R F‖ ≤ E := by
  classical
  have hLpos : 0 < L := by
    by_contra hh
    have hzero : L = 0 := Nat.eq_zero_of_not_pos hh
    rw [hzero, Nat.cast_zero, Real.log_zero] at hlogL
    linarith only [hlogL]
  have hlog (t : ℕ) (ht : L ≤ t) : 1 ≤ Real.log t :=
    hlogL.trans (Real.log_le_log (by exact_mod_cast hLpos) (by exact_mod_cast ht))
  have hlogR := hlog R hLR
  have hE : 0 ≤ E := (norm_nonneg _).trans (hF R (mem_Icc.mpr ⟨hLR, le_rfl⟩))
  have hdiff (t : ℕ) (ht : L ≤ t) : 0 ≤ (Real.log t)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹ := by
    have ht0 : (0 : ℝ) < t := by exact_mod_cast hLpos.trans_le ht
    have hlogt : 0 < Real.log t := zero_lt_one.trans_le (hlog t ht)
    have hmono := Real.log_le_log ht0 (show (t : ℝ) ≤ (t + 1 : ℕ) by exact_mod_cast Nat.le_succ t)
    exact sub_nonneg.mpr (inv_le_inv₀ (hlogt.trans_le hmono) hlogt |>.mpr hmono)
  have hnormdiff (t : ℕ) (ht : L ≤ t) :
      ‖(Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹‖ =
        (Real.log t)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hdiff t ht)]
  have htel : (∑ t ∈ Ico L R, ((Real.log t)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹)) =
      (Real.log L)⁻¹ - (Real.log R)⁻¹ := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun t : ℕ ↦ -(Real.log (t : ℝ))⁻¹) hLR
  simp only [finiteAbelTransform, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    _ ≤ ‖F R / (Real.log R : ℂ)‖ + ∑ t ∈ Ico L R,
        ‖F t * ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ E / Real.log R + ∑ t ∈ Ico L R, E * ((Real.log t)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹) := by
      apply add_le_add
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hlogR)]
        exact div_le_div_of_nonneg_right (hF R (mem_Icc.mpr ⟨hLR, le_rfl⟩)) (zero_lt_one.trans_le hlogR).le
      · apply sum_le_sum
        intro t ht
        have hLt := (mem_Ico.mp ht).1
        rw [norm_mul, hnormdiff t hLt]
        exact mul_le_mul_of_nonneg_right (hF t (mem_Icc.mpr ⟨hLt, (mem_Ico.mp ht).2.le⟩)) (hdiff t hLt)
    _ = E * (Real.log L)⁻¹ := by rw [← mul_sum, htel]; ring
    _ ≤ E := mul_le_of_le_one_right hE ((inv_le_one₀ (zero_lt_one.trans_le hlogL)).mpr hlogL)

end

end Erdos287.PairPrimeMoment
