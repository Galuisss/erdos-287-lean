import Erdos287.KuznetsovRadial.DilationDecay
import Erdos287.BesselTransform.KGlobalKernel

/-! Uniform spectral decay from actual weighted Euler integrals of a compact test. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def weightedKTestMass (f : ℝ → ℂ) : ℝ := ∫ u : ℝ, Real.exp (-u / 2) * ‖f u‖

lemma weightedKTestMass_nonneg (f : ℝ → ℂ) : 0 ≤ weightedKTestMass f :=
  integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

lemma integrable_weightedKTest {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖) := by fun_prop
  exact hcont.integrable_of_hasCompactSupport hc.norm.mul_left

lemma oppositeLogIntegral_weighted_bound (f : ℝ → ℂ)
    (hf : Integrable (fun u : ℝ => Real.exp (-u / 2) * ‖f u‖)) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      32 * Real.exp Real.pi * Real.sqrt (1 + |t|) * weightedKTestMass f := by
  let C : ℝ := 32 * Real.exp Real.pi * Real.sqrt (1 + |t|)
  calc
    _ ≤ ∫ u : ℝ, C * (Real.exp (-u / 2) * ‖f u‖) := by
      apply norm_integral_le_of_norm_le (hf.const_mul C)
      apply Eventually.of_forall
      intro u
      rw [norm_mul]
      calc
        _ ≤ (C / Real.sqrt (Real.exp u)) * ‖f u‖ :=
          mul_le_mul_of_nonneg_right (norm_oppositeSignKernel_global_argument (Real.exp_pos u) t) (norm_nonneg _)
        _ = _ := by
          rw [← Real.exp_half, show -u / 2 = -(u / 2) by ring, Real.exp_neg]
          ring
    _ = _ := integral_const_mul _ _

/-- The weighted six-derivative budget controls the entire real spectral line uniformly. -/
theorem oppositeLogIntegral_weighted_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (t : ℝ) :
    ‖oppositeLogIntegral f t‖ ≤
      (1024 * Real.exp Real.pi * (weightedKTestMass f +
        weightedKTestMass (kTestOperator (kTestOperator (kTestOperator f))))) / (1 + |t|) ^ 4 := by
  let F := kTestOperator (kTestOperator (kTestOperator f))
  have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
  have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hc))
  have hB0 := weightedKTestMass_nonneg f
  have hB6 := weightedKTestMass_nonneg F
  have hC : 0 ≤ 1024 * Real.exp Real.pi * (weightedKTestMass f + weightedKTestMass F) := by positivity
  rcases le_total |t| 1 with ht | ht
  · have hs : Real.sqrt (1 + |t|) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by linarith⟩
    have hb := oppositeLogIntegral_weighted_bound f (integrable_weightedKTest hf.continuous hc) t
    have hb' : ‖oppositeLogIntegral f t‖ ≤ 64 * Real.exp Real.pi * weightedKTestMass f := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass f by positivity)
      convert hh using 1 <;> ring
    have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
    have hh := mul_le_mul hb' hden (by positivity) (by positivity)
    dsimp only [F] at *
    nlinarith [mul_nonneg (Real.exp_pos Real.pi).le hB6]
  · have hs0 : Real.sqrt (1 + |t|) ≤ 1 + |t| :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [abs_nonneg t]⟩
    have hs : Real.sqrt (1 + |t|) ≤ 2 * |t| ^ 2 :=
      hs0.trans (by nlinarith [sq_nonneg (|t| - 1)])
    have hb := oppositeLogIntegral_weighted_bound F (integrable_weightedKTest hFs.continuous hFc) t
    have hb' : ‖oppositeLogIntegral F t‖ ≤
        64 * Real.exp Real.pi * |t| ^ 2 * weightedKTestMass F := by
      apply hb.trans
      have hh := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 32 * Real.exp Real.pi * weightedKTestMass F by positivity)
      convert hh using 1 <;> ring
    have ht0 : t ≠ 0 := by intro hh; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (64 * Real.exp Real.pi * |t| ^ 2 * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ((2 * |t|)⁻¹ ^ 6 * |t| ^ 2) * (64 * Real.exp Real.pi * weightedKTestMass F) := by ring
      _ ≤ ((1 / 4 : ℝ) * (1 + |t|)⁻¹ ^ 4) * (64 * Real.exp Real.pi * weightedKTestMass F) :=
        mul_le_mul_of_nonneg_right (six_derivative_frequency_loss ht) (by positivity)
      _ ≤ _ := by
        have hbmass : 16 * Real.exp Real.pi * weightedKTestMass F ≤
            1024 * Real.exp Real.pi * (weightedKTestMass f + weightedKTestMass F) := by
          nlinarith [Real.exp_pos Real.pi, mul_nonneg (Real.exp_pos Real.pi).le hB0,
            mul_nonneg (Real.exp_pos Real.pi).le hB6]
        have hh := div_le_div_of_nonneg_right hbmass (by positivity : 0 ≤ (1 + |t|) ^ 4)
        convert hh using 1 <;> simp only [div_eq_mul_inv, inv_pow] <;> ring

end
end Erdos287.KuznetsovRadial
