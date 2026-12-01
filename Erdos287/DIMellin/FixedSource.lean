import Erdos287.DIMellin.Budget
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedSource

/-! The original fixed source (6), with the genuine physical twist and natural minimum. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory PairPrimeMoment BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local irreducible] DICutoff.order

def naturalSourceGain (τ P₀ P : ℝ) : ℝ := (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2)

def fixedSourceCost (τ P₀ P : ℝ) : ℝ := Real.exp 1000000 * naturalSourceGain τ P₀ P

lemma naturalSourceGain_nonneg (τ P₀ P : ℝ) : 0 ≤ naturalSourceGain τ P₀ P := by unfold naturalSourceGain; positivity

lemma fixedSourceCost_nonneg (τ P₀ P : ℝ) : 0 ≤ fixedSourceCost τ P₀ P :=
  mul_nonneg (Real.exp_pos _).le (naturalSourceGain_nonneg _ _ _)

theorem nativeSource_exp_budget {P₀ P Y : ℝ} (negative : Bool) (τ : ℝ)
    (hP₀ : 0 < P₀) (hP : 0 < P) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    derivativeBudget (nativeSource negative τ P P₀ Y hY ξ) ≤ fixedSourceCost τ P₀ P * planeCauchyKernel ξ := by
  have hb := twistedPoissonMellinSource_exp_budget τ (signedSourceFrequency negative P P₀) hY ξ
  rw [signedSourceFrequency_abs hP hP₀ negative] at hb
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  apply hb.trans
  calc
    _ = (Real.exp 1000000 * (1 + |τ|) ^ (12 : ℕ) * ((1 + P / P₀) ^ 2)⁻¹) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (Real.exp 1000000 * (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2)) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by gcongr
    _ = _ := by simp only [fixedSourceCost, naturalSourceGain, planeCauchyKernel, div_eq_mul_inv]; ring

lemma fixedSourceCost_integrated_coefficient (U V P Q Y D τ P₀ E G : ℝ) :
    Real.exp 3200000 * blockCoefficient U V P Q Y D (fixedSourceCost τ P₀ P) E G =
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain τ P₀ P) E G := by
  rw [show Real.exp 4200000 = Real.exp 3200000 * Real.exp 1000000 by rw [← Real.exp_add]; norm_num]
  unfold blockCoefficient fixedSourceCost
  ring

end
end Erdos287.DIMellin
