import Erdos287.KuznetsovRadial.SameSignConvolutionEnergy
import Erdos287.KuznetsovRadial.SameSignHeatFourierIntegrable

/-! The actual high Hankel energy is the genuine native-J Fourier multiplier pairing. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma integral_heatConvolutionKernel_eq_pair {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) :
    (∫ p : ℝ × ℝ, heatConvolutionKernel g h p ∂volume.prod volume) =
      ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (cosineHeatDerivative g) (cosineHeatDerivative h) p ∂volume.prod volume := by
  calc
    _ = ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (cosineHeatDerivative g) (cosineHeatDerivative h) p.swap ∂volume.prod volume :=
      integral_congr_ae (Eventually.of_forall (heatConvolutionKernel_eq_swap g h))
    _ = _ := integral_prod_swap _

theorem highHankelEnergy_eq_fourierPair {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) :
    highHankelEnergy g h = -(1 / Real.pi ^ 2 : ℂ) *
      ∫ w : ℝ, (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
        conj (𝓕 (cosineHeatDerivative h) w) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hZp : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  rw [highHankelEnergy_eq_convolution g h hYp hZp, integral_heatConvolutionKernel_eq_pair g h]
  congr 1
  exact convolutionPairKernel_fourier
    (k := fun u : ℝ => (logTanhKernel u : ℂ))
    integrable_logTanhKernel.ofReal (integrable_cosineHeatDerivative g hYp)
    (integrable_cosineHeatDerivative h hZp) (integrable_cosineHeatDerivative_fourier h hZ)
    (continuous_cosineHeatDerivative h hZp) (norm_cosineHeatDerivative_le_budget h hZp)

def sameSignFourierEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w *
    sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) *
      conj (sameSignTransform h.physical ((Real.pi * w : ℝ) : ℂ))

lemma cosineHeatDerivative_fourier_product {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (w : ℝ) :
    (𝓕 (cosineHeatDerivative g) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
      conj (𝓕 (cosineHeatDerivative h) w) =
        (4 * Real.pi ^ 2 : ℂ) * sameSignFourierEnergyDensity g h w := by
  rw [cosineHeatDerivative_fourier g hY, cosineHeatDerivative_fourier h hZ]
  simp only [sameSignFourierEnergyDensity, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_pow]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- An exact actual-native transform identity before evaluating the elementary log-tanh multiplier. -/
theorem highHankelEnergy_eq_sameSignFourierEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) :
    highHankelEnergy g h = (-4 : ℂ) * ∫ w : ℝ, sameSignFourierEnergyDensity g h w := by
  rw [highHankelEnergy_eq_fourierPair g h hY hZ]
  simp_rw [cosineHeatDerivative_fourier_product g h hY hZ]
  rw [integral_const_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
