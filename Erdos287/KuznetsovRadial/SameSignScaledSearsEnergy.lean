import Erdos287.KuznetsovRadial.SameSignScaledEnergy

/-! Absolute positive-frequency native Sears energy for arbitrary positive physical dilation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma sameSignTransform_fun_neg (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f (-t) = sameSignTransform f t := by
  simp only [sameSignTransform_eq_physicalKernel, sameSignKernel_neg]

theorem integrable_sameSignDilatedEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) : Integrable (sameSignDilatedEnergyDensity g h a) := by
  let F := dilatedCosineSchwartz h hZ a (lt_of_lt_of_le zero_lt_one ha)
  let P := schwartzCoshVector F
  let B : ℝ := ∫ u : ℝ, ‖P u‖
  have he := dilatedSameSignTransform_fourier_ae h hZ ha
  have hc : Continuous (fun t : ℝ => -𝓕 P (t / Real.pi)) := by
    have hFT : Continuous (𝓕 P) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (integrable_schwartzCoshVector F)
    exact (hFT.comp (continuous_id.div_const Real.pi)).neg
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignTransform (dilatedPhysical h a) (t : ℂ)) :=
    hc.aestronglyMeasurable.congr he.symm
  have hb : ∀ᵐ t : ℝ, ‖sameSignTransform (dilatedPhysical h a) (t : ℂ)‖ ≤ B := by
    filter_upwards [he] with t ht
    rw [ht, norm_neg]
    exact Real.norm_fourier_le_integral_norm P _
  have hTc : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ)) := by
    apply Complex.continuous_ofReal.comp
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hfactor : AEStronglyMeasurable (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))) :=
    hTc.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hm)
  have hfactorB : ∀ᵐ t : ℝ, ‖(Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ))‖ ≤ B := by
    filter_upwards [hb] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_le_one _)).trans ht
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hfactor hfactorB
  exact hi.congr (Eventually.of_forall (fun t => by
    dsimp only [sameSignDilatedEnergyDensity]
    push_cast
    ring))

lemma sameSignDilatedEnergyDensity_neg {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a t : ℝ) :
    sameSignDilatedEnergyDensity g h a (-t) = sameSignDilatedEnergyDensity g h a t := by
  simp only [sameSignDilatedEnergyDensity, Complex.ofReal_neg, sameSignTransform_fun_neg,
    mul_neg, Real.tanh_neg]
  push_cast
  ring

/-- The true high Hankel pairing against arbitrary dilated compact tests has the complete native density. -/
theorem highDilatedHankelEnergy_eq_sears_positive {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    highDilatedHankelEnergy g h a = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  rw [highDilatedHankelEnergy_eq_sears_full g h hY hZ ha,
    integral_eq_positive_pair (integrable_sameSignDilatedEnergyDensity g h hY hZ ha)]
  simp_rw [sameSignDilatedEnergyDensity_neg, ← two_mul]
  rw [integral_const_mul]
  ring

end

end Erdos287.KuznetsovRadial
