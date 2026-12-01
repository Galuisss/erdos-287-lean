import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Source

/-! The actual two-frequency native source, with its full natural-length gain. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment BesselTransform
open scoped FourierTransform SchwartzMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local irreducible] sieveDimension M26 DICutoff.order

def signedSourceFrequency (negative : Bool) (P P₀ : ℝ) : ℝ := if negative then -(P / P₀) else P / P₀

def nativeSource (negative : Bool) (τ P P₀ Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) : LogTest Y :=
  twistedPoissonMellinSource DICutoff.order τ (signedSourceFrequency negative P P₀) Y hY ξ

def sourceCost (N τ P₀ P : ℝ) : ℝ :=
  N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2)

lemma sourceCost_nonneg {N : ℝ} (hN : 0 ≤ N) (τ P₀ P : ℝ) : 0 ≤ sourceCost N τ P₀ P := by
  unfold sourceCost
  positivity

lemma source_window_one {Y : ℝ} (hY : 100 * Real.exp 3 ≤ Y) : 1 ≤ Y := by
  have he : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  linarith

lemma signedSourceFrequency_abs {P P₀ : ℝ} (hP : 0 < P) (hP₀ : 0 < P₀) (negative : Bool) :
    |signedSourceFrequency negative P P₀| = P / P₀ := by
  cases negative <;> simp only [signedSourceFrequency, Bool.false_eq_true, ite_false, ite_true,
    abs_neg, abs_of_pos (div_pos hP hP₀)]

theorem nativeSource_budget_M26 {N P₀ P Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (negative : Bool) (τ : ℝ)
    (hP₀ : 0 < P₀) (hP : 0 < P) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    derivativeBudget (nativeSource negative τ P P₀ Y hY ξ) ≤ sourceCost N τ P₀ P * planeCauchyKernel ξ := by
  have hN0 := pos_of_M26_quarter_le hN
  have hb := twistedPoissonMellinSource_derivativeBudget_M26
    (a := signedSourceFrequency negative P P₀) hN τ hY ξ
  rw [signedSourceFrequency_abs hP hP₀ negative] at hb
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  apply hb.trans
  calc
    _ = (N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) * ((1 + P / P₀) ^ 2)⁻¹) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2)) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by gcongr
    _ = _ := by simp only [sourceCost, planeCauchyKernel, div_eq_mul_inv]

theorem continuous_nativeSource_physical (negative : Bool) (τ P P₀ Y : ℝ)
    (hY : 100 * Real.exp 3 ≤ Y) (x : ℝ) :
    Continuous (fun ξ : ℂ => (nativeSource negative τ P P₀ Y hY ξ).physical x) := by
  have hd : Continuous (physicalPoissonPlaneDensity DICutoff.order
      (twistedSchwartzPhi DICutoff.order τ) (signedSourceFrequency negative P P₀)) :=
    (𝓕 (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ)
      (signedSourceFrequency negative P P₀))).continuous
  simp_rw [nativeSource, twistedPoissonMellinSource_physical]
  by_cases hx : 0 < x
  · simp_rw [LogTest.mellinTwist_physical _ _ (zero_lt_one.trans_le (source_window_one hY)) hx]
    have hp : Continuous (fun ξ : ℂ => Complex.exp (-Complex.I * ((-2 * Real.pi * ξ.re : ℝ) : ℂ) * (Real.log (Y * x) : ℂ))) := by fun_prop
    exact hd.mul (hp.mul continuous_const)
  · simp only [LogTest.physical, ite_eq_right hx, mul_zero]
    exact continuous_const

end
end Erdos287.DIMellin
