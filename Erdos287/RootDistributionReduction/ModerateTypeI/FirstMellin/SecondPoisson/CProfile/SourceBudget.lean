import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Test
import Erdos287.DIMellin.FixedSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem typeISecondCSourceTest_derivativeBudget (a : ℝ) {Y : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (s t : ℝ) :
    BesselTransform.derivativeBudget (typeISecondCSourceTest a Y hY s t) ≤
      fixedSourceConstant ^ 11 / ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  have hp : 1 + |-2 * Real.pi * (s - t)| ≤ 8 * (1 + |s|) * (1 + |t|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    have hsub := abs_sub s t
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (s - t))
    nlinarith [abs_nonneg s, abs_nonneg t, mul_nonneg (abs_nonneg s) (abs_nonneg t)]
  have htw := BesselTransform.derivativeBudget_mellinTwist
    (typeISecondWideBump DICutoff.order Y hY) (-2 * Real.pi * (s - t))
  have htw' : BesselTransform.derivativeBudget
      ((typeISecondWideBump DICutoff.order Y hY).mellinTwist (-2 * Real.pi * (s - t))) ≤
      448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 * (1 + |s|) ^ 6 * (1 + |t|) ^ 6 := by
    apply htw.trans
    calc
      _ ≤ 448 * (8 * (1 + |s|) * (1 + |t|)) ^ (6 : ℕ) * fixedSourceConstant ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6) (by norm_num)
        · exact typeISecondWideBump_budget hY
        · exact BesselTransform.derivativeBudget_nonneg _
        · positivity
      _ = _ := by ring
  have hμ := typeIFirstMellinDensity_weighted6_envelope 0 a s
  simp only [abs_zero, add_zero, one_pow, mul_one] at hμ
  have hν := typeISecondLogPhiDensity_weighted6_envelope t
  rw [typeISecondCSourceTest, scaledSourceLogTest_derivativeBudget]
  simp only [norm_mul, geometricMellinPhase_norm, mul_one]
  calc
    _ ≤ (‖typeIFirstMellinDensity DICutoff.order 0 a s‖ *
        ‖typeISecondLogPhiDensity DICutoff.order t‖) *
        (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2 * (1 + |s|) ^ 6 * (1 + |t|) ^ 6) :=
      mul_le_mul_of_nonneg_left htw' (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((1 + |s|) ^ 6 * ‖typeIFirstMellinDensity DICutoff.order 0 a s‖) *
          ((1 + |t|) ^ 6 * ‖typeISecondLogPhiDensity DICutoff.order t‖)) := by ring
    _ ≤ (448 * 8 ^ (6 : ℕ) * fixedSourceConstant ^ 2) *
        (((2 : ℝ) ^ 7 * (fixedSourceConstant ^ 6 / (1 + |a|) ^ 2) / (1 + s ^ 2)) *
          ((2 : ℝ) ^ 7 * fixedSourceConstant ^ 2 / (1 + t ^ 2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hμ hν (by positivity) (by positivity)) (by positivity)
    _ = (448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 14) * fixedSourceConstant ^ 10 /
        ((1 + |a|) ^ 2 * ((1 + s ^ 2) * (1 + t ^ 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc : 448 * 8 ^ (6 : ℕ) * (2 : ℝ) ^ 14 ≤ fixedSourceConstant := by
        norm_num [fixedSourceConstant]
      convert mul_le_mul_of_nonneg_right hc (pow_nonneg hC0.le 10) using 1 <;> ring

theorem typeISecondCSourceTest_fixed_budget {P P₀ Y : ℝ}
    (hP : 0 < P) (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (ξ : ℂ) :
    BesselTransform.derivativeBudget
      (typeISecondCSourceTest (DIMellin.signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im) ≤
      DIMellin.fixedSourceCost 0 P₀ P * planeCauchyKernel ξ := by
  have hC : fixedSourceConstant ^ (11 : ℕ) ≤ Real.exp 1000000 :=
    (pow_le_pow_right₀ fixedSourceConstant_one_le (by norm_num : (11 : ℕ) ≤ 15)).trans
      fixedSourceConstant_pow_fifteen
  have hkernel : 0 ≤ planeCauchyKernel ξ := by unfold planeCauchyKernel; positivity
  apply (typeISecondCSourceTest_derivativeBudget _ hY ξ.re ξ.im).trans
  rw [DIMellin.signedSourceFrequency_abs hP hP₀ negative]
  have hg := natural_frequency_gain_le hP₀ hP
  rw [abs_of_pos (div_pos hP hP₀)] at hg
  calc
    _ = fixedSourceConstant ^ 11 * ((1 + P / P₀) ^ 2)⁻¹ * planeCauchyKernel ξ := by
      simp only [planeCauchyKernel, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ Real.exp 1000000 * min 1 ((P₀ / P) ^ 2) * planeCauchyKernel ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC hg (by positivity) (Real.exp_pos _).le) hkernel
    _ = _ := by simp only [DIMellin.fixedSourceCost, DIMellin.naturalSourceGain, abs_zero, add_zero, one_pow, one_mul]

end

end Erdos287.PairPrimeMoment
