import Erdos287.KuznetsovRadial.SameSignAbelEnergy

/-! The genuine Abel-energy pairing and its actual logarithmic Green kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma schwartzAbelEnergyKernel_indicator (F G : SchwartzMap ℝ ℂ) (q s t : ℝ) :
    schwartzAbelEnergyKernel F G (q, (s, t)) =
      (Iio (min s t)).indicator (fun r : ℝ => (abelGreenIntegrand s t r : ℂ) *
        (F s * conj (G t))) q := by
  by_cases hs : q < s <;> by_cases ht : q < t
  · simp only [schwartzAbelEnergyKernel, schwartzAbelIndicator, indicator_apply,
      mem_Ioi, mem_Iio, lt_min_iff, hs, ht, and_self, ite_true]
    simp only [schwartzAbelKernel, abelGreenIntegrand, Complex.real_smul,
      map_mul, map_div₀, map_one, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one]
    ring
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]
  · simp [schwartzAbelEnergyKernel, schwartzAbelIndicator, hs, ht, lt_min_iff]

lemma integral_schwartzAbelEnergyKernel_green (F G : SchwartzMap ℝ ℂ) (s t : ℝ) :
    (∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, (s, t))) =
      (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)) := by
  simp_rw [schwartzAbelEnergyKernel_indicator]
  rw [setIntegral_indicator measurableSet_Iio]
  have hs : Ioi (1 : ℝ) ∩ Iio (min s t) = Ioo 1 (min s t) := by ext x; simp [and_comm]
  rw [hs, ← integral_Ioc_eq_integral_Ioo, integral_mul_const, integral_complex_ofReal]
  rfl

def schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (symmetricAbelGreen p.1 p.2 : ℂ) * (F p.1 * conj (G p.2))

lemma measurable_schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Measurable (schwartzAbelGreenEnergyKernel F G) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ =>
      ∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, p)) :=
    (schwartzAbelEnergyKernel_measurable F G).stronglyMeasurable.integral_prod_left'
  have he : (fun p : ℝ × ℝ => ∫ q : ℝ in Ioi 1, schwartzAbelEnergyKernel F G (q, p)) =
      schwartzAbelGreenEnergyKernel F G :=
    funext (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2)
  rw [← he]
  exact hm.measurable

/-- Absolute convergence includes the logarithmic diagonal singularity of the true Green kernel. -/
theorem integrable_schwartzAbelGreenEnergyKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzAbelGreenEnergyKernel F G) (volume.prod volume) := by
  have hi := (integrable_schwartzAbelEnergyKernel F G).integral_prod_right
  apply hi.congr
  exact Eventually.of_forall (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2)

theorem schwartzAbelEnergy_eq_green (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      ∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume := by
  rw [← integral_schwartzAbelEnergyKernel F G,
    integral_prod_symm _ (integrable_schwartzAbelEnergyKernel F G)]
  exact integral_congr_ae (Eventually.of_forall (fun p => integral_schwartzAbelEnergyKernel_green F G p.1 p.2))

theorem hankelSourceTransform_abelKernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, schwartzAbelKernel (physicalCosineDerivativeSchwartz g hY) q s := by
  rw [hankelSourceTransform_classical_abel_inverse g hY hq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [schwartzAbelKernel]
  rw [physicalCosineDerivativeSchwartz_apply]

def highHankelEnergy {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) : ℂ :=
  ∫ q : ℝ in Ioi 1, (q : ℂ) * (hankelSourceTransform g q * conj (hankelSourceTransform h q))

/-- The actual high Hankel energy is the Green pairing of the actual source derivatives. -/
theorem highHankelEnergy_eq_green {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    highHankelEnergy g h = (4 / Real.pi ^ 2 : ℂ) *
      ∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel
        (physicalCosineDerivativeSchwartz g hY) (physicalCosineDerivativeSchwartz h hZ) p
        ∂volume.prod volume := by
  rw [← schwartzAbelEnergy_eq_green, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  dsimp only [highHankelEnergy]
  rw [hankelSourceTransform_abelKernel g hY hq, hankelSourceTransform_abelKernel h hZ hq,
    map_mul]
  have hc : conj (-(2 / Real.pi : ℂ)) = -(2 / Real.pi : ℂ) := by
    simp only [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal]
  rw [hc]
  ring

end

end Erdos287.KuznetsovRadial
