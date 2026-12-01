import Erdos287.KuznetsovRadial.SameSignNativeHankelPairing
import Erdos287.KuznetsovRadial.SameSignHankelComplement

/-! The actual Neumann projection pairs precisely with the low native Hankel radius. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma conj_nativeJNat_zero_real (x : ℝ) : conj (nativeJNat 0 x) = nativeJNat 0 x := by
  rw [nativeJNat_zero_real_integral]
  exact Complex.conj_ofReal _

def lowHankelPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) * hankelSourceTransform g p.1) *
    nativeJNat 0 ((p.2 * p.1 : ℝ) : ℂ) * conj (h.physical p.2)

theorem integrable_lowHankelPairKernel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (lowHankelPairKernel g h)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hR := (integrable_hankelSourceTransform_weight g hY).mono_set
    (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun r hr => hr.1)
  have hX : IntegrableOn h.physical (Ioi 0) := ((logTest_physical_contDiff h hZ).continuous.integrable_of_hasCompactSupport
    (logTest_physical_hasCompactSupport h hZ)).integrableOn (s := Ioi 0)
  have hc : Continuous (lowHankelPairKernel g h) := by
    unfold lowHankelPairKernel
    have hgc := continuous_hankelSourceTransform g hY
    have hhc := (logTest_physical_contDiff h hZ).continuous
    fun_prop
  apply (hR.norm.mul_prod hX.norm).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    rw [lowHankelPairKernel, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_nativeJNat_zero_real_le_one (p.2 * p.1))) (norm_nonneg _))

lemma integral_lowHankelPairKernel_right {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (r : ℝ) :
    (∫ x : ℝ in Ioi 0, lowHankelPairKernel g h (r, x)) = hankelEnergyIntegrand g h r := by
  have hh : (∫ x : ℝ in Ioi 0, nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (h.physical x)) =
      conj (hankelSourceTransform h r) := by
    rw [hankelSourceTransform, ← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [map_mul]
      have he : (r : ℂ) * (x : ℂ) = ((x * r : ℝ) : ℂ) := by push_cast; ring
      rw [he, conj_nativeJNat_zero_real])
  change (∫ x : ℝ in Ioi 0, ((r : ℂ) * hankelSourceTransform g r) *
    nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (h.physical x)) = _
  simp_rw [mul_assoc]
  simp_rw [integral_const_mul]
  rw [hh]
  rfl

lemma integral_lowHankelPairKernel_left {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    {x : ℝ} (hx : 0 < x) :
    (∫ r : ℝ in Ioc 0 1, lowHankelPairKernel g h (r, x)) =
      neumannProjection g x * conj (h.physical x) / (x : ℂ) := by
  have hh := neumannProjection_eq_lowHankelIntegral g hx
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  rw [hh]
  change (∫ r : ℝ in Ioc 0 1, ((r : ℂ) * hankelSourceTransform g r) *
    nativeJNat 0 ((x * r : ℝ) : ℂ) * conj (h.physical x)) = _
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (∫ r : ℝ in Ioc 0 1, nativeJNat 0 ((x * r : ℝ) : ℂ) *
        ((r : ℂ) * hankelSourceTransform g r)) * conj (h.physical x) := by
      rw [integral_mul_const]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by dsimp only; ring)
    _ = _ := by field_simp

theorem neumannProjection_pairing_eq_lowHankel {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 0 < Y) (hZ : 0 < Z) :
    (∫ x : ℝ in Ioi 0, neumannProjection g x * conj (h.physical x) / (x : ℂ)) =
      ∫ r : ℝ in Ioc 0 1, hankelEnergyIntegrand g h r := by
  have hh := integral_integral_swap (f := fun r x : ℝ => lowHankelPairKernel g h (r, x))
    (integrable_lowHankelPairKernel g h hY hZ)
  simp_rw [integral_lowHankelPairKernel_right] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  exact (integral_lowHankelPairKernel_left g h hx).symm

end

end Erdos287.KuznetsovRadial
