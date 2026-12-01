import Erdos287.KuznetsovRadial.SameSignSonineRadial

/-! Genuine radial Hankel sources and the absolutely integrable native Sonine frequency shift. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def radialInverseSource (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ q : ℝ in Ioi 0, nativeJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)

def radialShiftedSource (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ q : ℝ in Ioi 0,
    nativeJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) * ((q : ℂ) * H q)

def radialSonineSourceJoint (H : ℝ → ℂ) (x : ℝ) (qr : ℝ × ℝ) : ℂ :=
  (qr.2 : ℂ) * (nativeJNat 0 (((qr.1 * qr.2 : ℝ) : ℂ)) *
    sonineBesselKernel 1 x qr.2) * ((qr.1 : ℂ) * H qr.1)

lemma integrable_radialInverseSource_kernel {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun q : ℝ => nativeJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)) (Ioi 0) := by
  have hc : Continuous (fun q : ℝ => nativeJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)) := by
    fun_prop
  apply hi.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun q => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_nativeJNat_zero_real_le_one (q * x)))

lemma continuous_radialInverseSource {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) : Continuous (radialInverseSource H) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Complex.continuous_ofReal.continuousAt.mul
  apply continuousAt_of_dominated (bound := fun q : ℝ => ‖(q : ℂ) * H q‖)
  · exact Eventually.of_forall (fun y => (integrable_radialInverseSource_kernel hH hi y).aestronglyMeasurable)
  · exact Eventually.of_forall (fun y => Eventually.of_forall (fun q => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_nativeJNat_zero_real_le_one (q * y))))
  · exact hi.norm
  · exact Eventually.of_forall (fun q => (by fun_prop : Continuous
      (fun y : ℝ => nativeJNat 0 (((q * y : ℝ) : ℂ)) * ((q : ℂ) * H q))).continuousAt)

lemma integrable_radialSonineSourceJoint {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (radialSonineSourceJoint H x)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 x))) := by
  have hK : Continuous (sonineBesselKernel 1 x) := continuous_sonineBesselKernel 1 x
  have hc : Continuous (radialSonineSourceJoint H x) := by
    unfold radialSonineSourceJoint
    fun_prop
  have hconst : IntegrableOn (fun _r : ℝ => x * Real.exp (x ^ 2 / 4)) (Ioc 0 x) :=
    integrableOn_const (by simp)
  apply (hi.norm.mul_prod hconst).mono' hc.aestronglyMeasurable
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hc.norm.measurable (by fun_prop))]
  filter_upwards with q
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hJ := norm_nativeJNat_zero_real_le_one (q * r)
  have hB : ‖sonineBesselKernel 1 x r‖ ≤ Real.exp (x ^ 2 / 4) := by
    simpa only [one_pow, one_mul] using norm_sonineBesselKernel_le (p := 1) hx ⟨hr.1.le, hr.2⟩
  change ‖radialSonineSourceJoint H x (q, r)‖ ≤ ‖(q : ℂ) * H q‖ * (x * Real.exp (x ^ 2 / 4))
  calc
    _ = r * (‖nativeJNat 0 (((q * r : ℝ) : ℂ))‖ * ‖sonineBesselKernel 1 x r‖) *
        ‖(q : ℂ) * H q‖ := by
      rw [radialSonineSourceJoint, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
    _ ≤ x * (1 * Real.exp (x ^ 2 / 4)) * ‖(q : ℂ) * H q‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hr.2 (mul_le_mul hJ hB (norm_nonneg _) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx) (norm_nonneg _)
    _ = _ := by ring

/-- The physical Sonine operator genuinely shifts every integrable radial Hankel source. -/
theorem radialShiftedSource_eq_sonine {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    radialShiftedSource H x = radialInverseSource H x -
      ((x : ℂ) / 2) * ∫ r : ℝ in 0..x, radialInverseSource H r *
        besselSeries 1 (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ)) := by
  have hj := integrable_radialSonineSourceJoint hH hi hx
  have htail : (∫ q : ℝ in Ioi 0, ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r)) =
      ∫ r : ℝ in 0..x, radialInverseSource H r * sonineBesselKernel 1 x r := by
    simp_rw [intervalIntegral.integral_of_le hx]
    rw [integral_integral_swap (f := fun q r : ℝ => radialSonineSourceJoint H x (q, r)) hj]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    have he (q : ℝ) : radialSonineSourceJoint H x (q, r) =
        ((r : ℂ) * (nativeJNat 0 (((q * r : ℝ) : ℂ)) * ((q : ℂ) * H q))) *
          sonineBesselKernel 1 x r := by unfold radialSonineSourceJoint; ring
    simp_rw [he]
    rw [integral_mul_const, integral_const_mul]
    rfl
  have he (q : ℝ) : nativeJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) * ((q : ℂ) * H q) =
      nativeJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q) -
        (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r) := by
    rw [nativeJNat_zero_sqrt_add_one]
    simp only [radialSonineSourceJoint, sonineBesselKernel, one_pow, one_mul, neg_div]
    rw [intervalIntegral.integral_mul_const]
    ring
  have ht : IntegrableOn (fun q : ℝ =>
      (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r)) (Ioi 0) := by
    apply (hj.integral_prod_left.const_mul (1 / 2 : ℂ)).congr
    exact Eventually.of_forall (fun q => by
      dsimp only
      rw [intervalIntegral.integral_of_le hx])
  unfold radialShiftedSource
  simp_rw [he]
  rw [integral_sub (integrable_radialInverseSource_kernel hH hi x) ht,
    integral_const_mul, htail]
  simp only [sonineBesselKernel, one_pow, one_mul, neg_div]
  let A : ℂ := ∫ q : ℝ in Ioi 0, nativeJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)
  let B : ℂ := ∫ r : ℝ in 0..x, radialInverseSource H r *
    besselSeries 1 (((-((x ^ 2 - r ^ 2) / 4) : ℝ) : ℂ))
  change (x : ℂ) * (A - (1 / 2 : ℂ) * B) = (x : ℂ) * A - ((x : ℂ) / 2) * B
  ring

end

end Erdos287.KuznetsovRadial
