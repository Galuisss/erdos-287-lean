import Erdos287.KuznetsovRadial.SameSignCutoffRegularDecay

/-! The actual weighted sixfold Euler identity gives a uniform fifth regular spectral weight. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma fifth_from_six_frequency_loss {s : ℝ} (hs : 1 ≤ s) :
    (2 * s)⁻¹ ^ 6 * s ≤ (1 / 2 : ℝ) / (1 + s) ^ 5 := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  apply (le_div_iff₀ (by positivity : 0 < (1 + s) ^ 5)).mpr
  calc
    _ ≤ ((2 * s)⁻¹ ^ 6 * s) * (2 * s) ^ 5 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s) (by linarith : 1 + s ≤ 2 * s) 5) (by positivity)
    _ = _ := by field_simp
      <;> ring

theorem oppositeLogIntegral_weighted_fifth_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      (2048 * Real.exp Real.pi * (weightedKTestMass f +
        weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))))) / (1 + |t|) ^ 5 := by
  let F := kTestOperator (kTestOperator (kTestOperator f))
  have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
  have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hc))
  have hB0 := weightedKTestMass_nonneg f
  have hB6 := weightedKTestMass_nonneg F
  rcases le_total |t| 1 with ht | ht
  · have hs : Real.sqrt (1 + |t|) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have hb := oppositeLogIntegral_weighted_bound f (integrable_weightedKTest hf.continuous hc) t
    have hb' : ‖oppositeLogIntegral f t‖ ≤ 64 * Real.exp Real.pi * weightedKTestMass f := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass f by positivity)
      convert hh using 1 <;> ring
    have hden : (1 + |t|) ^ 5 ≤ (32 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = _ := by norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 5)).mpr
    have hh := mul_le_mul hb' hden (by positivity) (by positivity)
    dsimp only [F] at *
    nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB6]
  · have hs : Real.sqrt (1 + |t|) ≤ 2 * |t| := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (|t| - 1)]
    have hb := oppositeLogIntegral_weighted_bound F (integrable_weightedKTest hFs.continuous hFc) t
    have hb' : ‖oppositeLogIntegral F t‖ ≤ 64 * Real.exp Real.pi * |t| * weightedKTestMass F := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass F by positivity)
      convert hh using 1 <;> ring
    have ht0 : t ≠ 0 := by intro hh; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (64 * Real.exp Real.pi * |t| * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (64 * Real.exp Real.pi * weightedKTestMass F) * ((2 * |t|)⁻¹ ^ 6 * |t|) := by ring
      _ ≤ (64 * Real.exp Real.pi * weightedKTestMass F) * ((1 / 2 : ℝ) / (1 + |t|) ^ 5) :=
        mul_le_mul_of_nonneg_left (fifth_from_six_frequency_loss ht) (by positivity)
      _ = (32 * Real.exp Real.pi * weightedKTestMass F) / (1 + |t|) ^ 5 := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [F] at *
        nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB0,
          mul_nonneg (Real.exp_pos Real.pi).le hB6]

/-- One genuine fifth-decay budget controls all expanding actual source cutoffs. -/
theorem norm_oppositeSignTransform_cutoffVolterraSource_fifth {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (2048 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  apply (oppositeLogIntegral_weighted_fifth_decay (cutoffMellinSource_contDiff _ R)
    (cutoffMellinSource_hasCompactSupport _ (zero_lt_one.trans_le hR).ne') t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cutoff_weighted_K_budget _ hR) (by positivity)

end

end Erdos287.KuznetsovRadial
