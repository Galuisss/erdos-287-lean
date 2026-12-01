import Erdos287.KuznetsovRadial.SameSignHankelSchwartz

/-! Exact Fubini identification of the actual Neumann source projection with low Hankel radius. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem hankelSourceTransform_logIntegral {Y : ℝ} (g : LogTest Y) (s : ℝ) :
    hankelSourceTransform g s = ∫ u : ℝ,
      (Real.exp u : ℂ) * nativeJNat 0 ((s * Real.exp u : ℝ) : ℂ) * g.profile u := by
  rw [hankelSourceTransform, ← integral_comp_exp]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Algebra.smul_def]
  change (Real.exp u : ℂ) * (nativeJNat 0 ((s : ℂ) * (Real.exp u : ℂ)) * g.profile u) = _
  push_cast
  ring

def lowHankelSourceKernel {Y : ℝ} (g : LogTest Y) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * nativeJNat 0 ((x * p.1 : ℝ) : ℂ) *
    ((Real.exp p.2 : ℂ) * nativeJNat 0 ((p.1 * Real.exp p.2 : ℝ) : ℂ) * g.profile p.2)

lemma norm_lowHankelSourceKernel_le {Y : ℝ} (g : LogTest Y) (x : ℝ) (p : ℝ × ℝ) :
    ‖lowHankelSourceKernel g x p‖ ≤ |p.1| * (Real.exp p.2 * ‖g.profile p.2‖) := by
  have hx := norm_nativeJNat_zero_real_le_one (x * p.1)
  have hy := norm_nativeJNat_zero_real_le_one (p.1 * Real.exp p.2)
  rw [lowHankelSourceKernel, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos p.2)]
  calc
    _ ≤ |p.1| * 1 * (Real.exp p.2 * 1 * ‖g.profile p.2‖) := by gcongr
    _ = _ := by ring

lemma integrable_lowHankelSourceKernel {Y : ℝ} (g : LogTest Y) (x : ℝ) :
    Integrable (lowHankelSourceKernel g x)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hr : IntegrableOn (fun r : ℝ => |r|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (continuous_abs.intervalIntegrable 0 1)
  have hu : Integrable (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
    have hc : Continuous (fun u : ℝ => Real.exp u * ‖g.profile u‖) := by
      have hgc := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hc : Continuous (lowHankelSourceKernel g x) := by
    unfold lowHankelSourceKernel
    have hgc := g.smooth.continuous
    fun_prop
  exact (hr.mul_prod hu).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_lowHankelSourceKernel_le g x))

lemma integral_lowHankelSourceKernel_left {Y : ℝ} (g : LogTest Y) (x u : ℝ) :
    (∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u)) =
      ((Real.exp u : ℂ) * hankelZeroLowKernel x (Real.exp u)) * g.profile u := by
  rw [hankelZeroLowKernel, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [mul_comm (Real.exp u : ℂ), ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  simp only [lowHankelSourceKernel, Prod.fst, Prod.snd, Complex.ofReal_mul]
  rw [mul_comm (r : ℂ) (Real.exp u : ℂ)]
  ring

lemma integral_lowHankelSourceKernel_right {Y : ℝ} (g : LogTest Y) (x r : ℝ) :
    (∫ u : ℝ, lowHankelSourceKernel g x (r, u)) =
      (r : ℂ) * nativeJNat 0 ((x * r : ℝ) : ℂ) * hankelSourceTransform g r := by
  rw [hankelSourceTransform_logIntegral, ← integral_const_mul]
  rfl

/-- The actual Neumann projection is precisely the radius-one part of genuine Hankel inversion. -/
theorem neumannProjection_eq_lowHankelIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = (x : ℂ) * ∫ r : ℝ in 0..1,
      nativeJNat 0 ((x * r : ℝ) : ℂ) * ((r : ℂ) * hankelSourceTransform g r) := by
  rw [neumannProjection_eq_hankelZeroLowIntegral g hx]
  calc
    _ = (x : ℂ) * ∫ u : ℝ, ∫ r : ℝ in Ioc 0 1, lowHankelSourceKernel g x (r, u) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by dsimp only; rw [integral_lowHankelSourceKernel_left]; ring)
    _ = (x : ℂ) * ∫ r : ℝ in Ioc 0 1, ∫ u : ℝ, lowHankelSourceKernel g x (r, u) := by
      rw [integral_integral_swap (f := fun r u : ℝ => lowHankelSourceKernel g x (r, u))
        (integrable_lowHankelSourceKernel g x)]
    _ = _ := by
      simp_rw [integral_lowHankelSourceKernel_right]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by ring)

end

end Erdos287.KuznetsovRadial
