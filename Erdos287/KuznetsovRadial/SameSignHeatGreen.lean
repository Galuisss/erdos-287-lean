import Erdos287.KuznetsovRadial.SameSignCoshIntegrability
import Erdos287.KuznetsovRadial.SameSignHeatDerivative

/-! The actual high Hankel pairing in exact logarithmic hyperbolic coordinates. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def heatGreenEnergyKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen (Real.cosh p.1) (Real.cosh p.2) : ℂ) *
    (cosineHeatDerivative g p.1 * conj (cosineHeatDerivative h p.2))

lemma heatGreenEnergyKernel_eq_pullback {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    heatGreenEnergyKernel g h = coshPairPullback (schwartzAbelGreenEnergyKernel
      (physicalCosineDerivativeSchwartz g hY) (physicalCosineDerivativeSchwartz h hZ)) := by
  funext p
  simp only [heatGreenEnergyKernel, coshPairPullback, schwartzAbelGreenEnergyKernel,
    cosineHeatDerivative, physicalCosineDerivativeSchwartz_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem integrable_heatGreenEnergyKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (heatGreenEnergyKernel g h)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [heatGreenEnergyKernel_eq_pullback g h hY hZ]
  apply integrable_coshPairPullback (measurable_schwartzAbelGreenEnergyKernel _ _)
  have hh := (integrable_schwartzAbelGreenEnergyKernel
    (physicalCosineDerivativeSchwartz g hY) (physicalCosineDerivativeSchwartz h hZ)).restrict
    (s := Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ))
  simpa only [Measure.prod_restrict] using hh

def heatLogTanhDifferenceKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) : ℂ :=
  ((logTanhKernel (p.1 + p.2) - logTanhKernel (p.1 - p.2) : ℝ) : ℂ) *
    (cosineHeatDerivative g p.1 * conj (cosineHeatDerivative h p.2))

lemma heatGreenEnergyKernel_ae {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) :
    heatGreenEnergyKernel g h =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))]
      fun p => (1 / 2 : ℂ) * heatLogTanhDifferenceKernel g h p := by
  have hn : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact Eventually.of_forall (fun u => (ae_restrict_of_ae (volume.ae_ne u)).mono (fun v hv => hv.symm))
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hn, hp] with p hne hp
  dsimp only [heatGreenEnergyKernel, heatLogTanhDifferenceKernel]
  rw [symmetricAbelGreen_hyperbolic hp.1 hp.2 hne, Complex.ofReal_mul]
  norm_num
  ring

theorem integrable_heatLogTanhDifferenceKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (heatLogTanhDifferenceKernel g h)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hh := ((integrable_heatGreenEnergyKernel g h hY hZ).congr (heatGreenEnergyKernel_ae g h)).const_mul (2 : ℂ)
  simpa only [show (fun p : ℝ × ℝ => (2 : ℂ) * ((1 / 2 : ℂ) * heatLogTanhDifferenceKernel g h p)) =
    heatLogTanhDifferenceKernel g h from funext (fun p => by ring)] using hh

/-- The exact actual high Hankel pairing becomes the log-tanh difference energy. -/
theorem highHankelEnergy_eq_heatLogTanhDifference {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    highHankelEnergy g h = (2 / Real.pi ^ 2 : ℂ) *
      ∫ p : ℝ × ℝ, heatLogTanhDifferenceKernel g h p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [highHankelEnergy_eq_green g h hY hZ, integral_schwartzAbelGreenEnergyKernel_hyperbolic]
  have he : (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
      (symmetricAbelGreen (Real.cosh u) (Real.cosh v) : ℂ) *
        ((Real.sinh u • physicalCosineDerivativeSchwartz g hY (Real.cosh u)) *
          conj (Real.sinh v • physicalCosineDerivativeSchwartz h hZ (Real.cosh v)))) =
      ∫ p : ℝ × ℝ, heatGreenEnergyKernel g h p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [integral_prod _ (integrable_heatGreenEnergyKernel g h hY hZ)]
    simp only [heatGreenEnergyKernel, cosineHeatDerivative, physicalCosineDerivativeSchwartz_apply]
  rw [he, integral_congr_ae (heatGreenEnergyKernel_ae g h), integral_const_mul]
  ring

end

end Erdos287.KuznetsovRadial
