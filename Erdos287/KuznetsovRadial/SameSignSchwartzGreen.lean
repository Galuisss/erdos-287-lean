import Erdos287.KuznetsovRadial.SameSignSchwartzHeatFourier

/-! The complete positive Abel Green pairing for arbitrary actual Schwartz source derivatives. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def schwartzHeatGreenKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen (Real.cosh p.1) (Real.cosh p.2) : ℂ) *
    (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

lemma schwartzHeatGreenKernel_eq_pullback (F G : SchwartzMap ℝ ℂ) :
    schwartzHeatGreenKernel F G = coshPairPullback (schwartzAbelGreenEnergyKernel F G) := by
  funext p
  simp only [schwartzHeatGreenKernel, coshPairPullback, schwartzAbelGreenEnergyKernel,
    schwartzHeatVector, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem integrable_schwartzHeatGreenKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatGreenKernel F G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [schwartzHeatGreenKernel_eq_pullback]
  apply integrable_coshPairPullback (measurable_schwartzAbelGreenEnergyKernel F G)
  have hh := (integrable_schwartzAbelGreenEnergyKernel F G).restrict (s := Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ))
  simpa only [Measure.prod_restrict] using hh

def schwartzHeatLogDifferenceKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  ((logTanhKernel (p.1 + p.2) - logTanhKernel (p.1 - p.2) : ℝ) : ℂ) *
    (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

lemma schwartzHeatGreenKernel_ae (F G : SchwartzMap ℝ ℂ) :
    schwartzHeatGreenKernel F G =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))]
      fun p => (1 / 2 : ℂ) * schwartzHeatLogDifferenceKernel F G p := by
  have hn : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))), p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact Eventually.of_forall (fun u => (ae_restrict_of_ae (volume.ae_ne u)).mono (fun v hv => hv.symm))
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hn, hp] with p hne hp
  dsimp only [schwartzHeatGreenKernel, schwartzHeatLogDifferenceKernel]
  rw [symmetricAbelGreen_hyperbolic hp.1 hp.2 hne, Complex.ofReal_mul]
  norm_num
  ring

theorem integrable_schwartzHeatLogDifferenceKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatLogDifferenceKernel F G)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hh := ((integrable_schwartzHeatGreenKernel F G).congr (schwartzHeatGreenKernel_ae F G)).const_mul (2 : ℂ)
  simpa only [show (fun p : ℝ × ℝ => (2 : ℂ) * ((1 / 2 : ℂ) * schwartzHeatLogDifferenceKernel F G p)) =
    schwartzHeatLogDifferenceKernel F G from funext (fun p => by ring)] using hh

theorem schwartzAbelEnergy_eq_heatLogDifference (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatLogDifferenceKernel F G p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [schwartzAbelEnergy_eq_green, integral_schwartzAbelGreenEnergyKernel_hyperbolic]
  change (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, schwartzHeatGreenKernel F G (u, v)) = _
  rw [← integral_prod _ (integrable_schwartzHeatGreenKernel F G),
    integral_congr_ae (schwartzHeatGreenKernel_ae F G), integral_const_mul]

end

end Erdos287.KuznetsovRadial
