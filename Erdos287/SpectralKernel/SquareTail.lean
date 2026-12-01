import Erdos287.SpectralKernel.Decay

/-! The logarithmically weighted square-integrability of the actual decaying Bessel solution. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter

theorem K_square_log_upper (r : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    K r x ^ 2 / x ≤ K r (1 / 2) ^ 2 * Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have hs := pow_le_pow_left₀ (K_pos r hx0).le (K_exponential_upper r hx) 2
  have he : (Real.exp (-x / 2) * K r (1 / 2)) ^ 2 = K r (1 / 2) ^ 2 * Real.exp (-x) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    have harg : -x / 2 + -x / 2 = -x := by ring
    rw [harg, mul_comm]
  rw [he] at hs
  exact (div_le_self (sq_nonneg _) hx).trans hs

theorem integrable_K_square_log_tail (r : ℝ) :
    IntegrableOn (fun x => K r x ^ 2 / x) (Ici (1 : ℝ)) := by
  have hc : ContinuousOn (fun x => K r x ^ 2 / x) (Ici (1 : ℝ)) :=
    ((continuousOn_K r (by norm_num : (0 : ℝ) < 1)).pow 2).div continuousOn_id
      (fun x hx => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx).ne')
  have hi : IntegrableOn (fun x : ℝ => K r (1 / 2) ^ 2 * Real.exp (-x)) (Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    change Integrable (fun x : ℝ => K r (1 / 2) ^ 2 * Real.exp (-x)) (volume.restrict (Ioi (1 : ℝ)))
    simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul (K r (1 / 2) ^ 2)
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  change (1 : ℝ) ≤ x at hx
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith : 0 ≤ x))]
  exact K_square_log_upper r hx

theorem integrable_K_square_log_positive_tail (r : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x => K r x ^ 2 / x) (Ici b) := by
  by_cases hb1 : 1 ≤ b
  · exact (integrable_K_square_log_tail r).mono_set (Ici_subset_Ici.mpr hb1)
  have hc : ContinuousOn (fun x => K r x ^ 2 / x) (Icc b 1) :=
    (((continuousOn_K r hb).mono Icc_subset_Ici_self).pow 2).div continuousOn_id
      (fun x hx => (hb.trans_le hx.1).ne')
  have hi : IntegrableOn (fun x => K r x ^ 2 / x) (Icc b 1) := hc.integrableOn_compact isCompact_Icc
  have heq : Ici b = Icc b 1 ∪ Ici 1 := by ext x; simp only [mem_Ici, mem_union, mem_Icc]; constructor <;> grind
  rw [heq]
  exact hi.union (integrable_K_square_log_tail r)

end

end Erdos287.SpectralKernel
