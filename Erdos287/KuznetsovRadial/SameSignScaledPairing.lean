import Erdos287.KuznetsovRadial.SameSignScaledHankelPairing
import Erdos287.KuznetsovRadial.SameSignScaledSearsEnergy
import Erdos287.KuznetsovRadial.SameSignNeumannPairing

/-! Actual physical–Neumann Sears pairings against compact tests at every positive physical height. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def lowDilatedPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) * hankelSourceTransform g p.1) *
    nativeJNat 0 ((p.2 * p.1 : ℝ) : ℂ) * conj (dilatedPhysical h a p.2)

theorem integrable_lowDilatedPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    Integrable (lowDilatedPairKernel g h a)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hR := (integrable_hankelSourceTransform_weight g hY).mono_set
    (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun r hr => hr.1)
  have hX := (integrable_dilatedPhysical h hZ ha).integrableOn (s := Ioi 0)
  have hc : Continuous (lowDilatedPairKernel g h a) := by
    unfold lowDilatedPairKernel
    have hgc := continuous_hankelSourceTransform g hY
    have hhc := continuous_dilatedPhysical h hZ a
    fun_prop
  apply (hR.norm.mul_prod hX.norm).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    rw [lowDilatedPairKernel, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_nativeJNat_zero_real_le_one (p.2 * p.1))) (norm_nonneg _))

lemma integral_lowDilatedPairKernel_right {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ x : ℝ in Ioi 0, lowDilatedPairKernel g h a (r, x)) = dilatedHankelEnergyIntegrand g h a r := by
  have hh : (∫ x : ℝ in Ioi 0, nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) =
      conj (dilatedHankelSource h a r) := by
    rw [dilatedHankelSource_eq_integral h ha, ← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [map_mul, conj_nativeJNat_zero_real]
      congr 2
      ring)
  change (∫ x : ℝ in Ioi 0, ((r : ℂ) * hankelSourceTransform g r) *
    nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  simp_rw [mul_assoc, integral_const_mul]
  rw [hh]
  rfl

lemma integral_lowDilatedPairKernel_left {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ r : ℝ in Ioc 0 1, lowDilatedPairKernel g h a (r, x)) =
      neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ) := by
  have hh := neumannProjection_eq_lowHankelIntegral g hx
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  rw [hh]
  change (∫ r : ℝ in Ioc 0 1, ((r : ℂ) * hankelSourceTransform g r) *
    nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (dilatedPhysical h a x)) = _
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (∫ r : ℝ in Ioc 0 1, nativeJNat 0 ((x * r : ℝ) : ℂ) *
        ((r : ℂ) * hankelSourceTransform g r)) * conj (dilatedPhysical h a x) := by
      rw [integral_mul_const]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by dsimp only; ring)
    _ = _ := by field_simp

theorem neumannProjection_dilated_pairing_eq_lowHankel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ r : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a r := by
  have hh := integral_integral_swap (f := fun r x : ℝ => lowDilatedPairKernel g h a (r, x))
    (integrable_lowDilatedPairKernel g h hY hZ ha)
  simp_rw [integral_lowDilatedPairKernel_right g h ha] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  exact (integral_lowDilatedPairKernel_left g h a hx).symm

/-- Genuine compact-source Sears pairing with a test centered at arbitrary positive physical height. -/
theorem physical_dilated_pairing_eq_neumann_add_sears {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 0 < Z) {a : ℝ} (ha : 1 ≤ a) :
    (∫ x : ℝ in Ioi 0, g.physical x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (dilatedPhysical h a x) / (x : ℂ)) +
        (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [hankelSourceTransform_dilated_parseval g h hYp hZ ha0,
    neumannProjection_dilated_pairing_eq_lowHankel g h hYp hZ ha0,
    ← highDilatedHankelEnergy_eq_sears_positive g h hY hZ ha]
  have hh := intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_dilatedHankelEnergyIntegrand g h hYp hZ ha0).integrableOn (by norm_num : (0 : ℝ) ≤ 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  change (∫ x : ℝ in Ioi 0, dilatedHankelEnergyIntegrand g h a x) - highDilatedHankelEnergy g h a =
    ∫ x : ℝ in Ioc 0 1, dilatedHankelEnergyIntegrand g h a x at hh
  linear_combination hh

end

end Erdos287.KuznetsovRadial
