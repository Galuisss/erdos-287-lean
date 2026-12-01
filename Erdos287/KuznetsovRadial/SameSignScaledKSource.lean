import Erdos287.KuznetsovRadial.SameSignScaledBoundary

/-! Genuine jointly integrable K/source Fubini for arbitrary positive physical dilation. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def dilatedKSourceJoint {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp (p.2 + Real.log a) : ℂ)) p.1) * g.profile p.2

lemma norm_dilatedKSourceJoint_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖dilatedKSourceJoint g a ν ε p‖ ≤
      (2 * SpectralKernel.integrand ν.re (ε * (a * (Real.exp (-10) / Y))) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [dilatedKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Real.exp (-10) / Y ≤ Real.exp p.2 :=
    (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window p.2 hu).1)
  have hl' : a * (Real.exp (-10) / Y) ≤ Real.exp (p.2 + Real.log a) := by
    rw [Real.exp_add, Real.exp_log ha, mul_comm (Real.exp p.2) a]
    exact mul_le_mul_of_nonneg_left hl ha.le
  have hheight : SpectralKernel.integrand ν.re (ε * Real.exp (p.2 + Real.log a)) p.1 ≤
      SpectralKernel.integrand ν.re (ε * (a * (Real.exp (-10) / Y))) p.1 := by
    unfold SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl' hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp (p.2 + Real.log a)) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp (p.2 + Real.log a)) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [dilatedKSourceJoint, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))) (norm_nonneg _)

theorem integrable_dilatedKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ} (ha : 0 < a)
    (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (dilatedKSourceJoint g a ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * (a * (Real.exp (-10) / Y)) := by positivity
  have hc : Continuous (dilatedKSourceJoint g a ν ε) := by
    unfold dilatedKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_dilatedKSourceJoint_le g hY ha ν hε))

lemma dilatedKSourceJoint_integral_v {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
      mul_pos hε (Real.exp_pos (u + Real.log a))
  simp only [dilatedKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

lemma dilatedKSourceJoint_integral_u {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKSourceJoint, complexKIntegrand]
    rw [Real.exp_add, Real.exp_log ha]
    have hh := dampedCosine_exp_pair ε (a * Real.cosh v * Real.exp u)
    simp only [Complex.ofReal_mul] at hh
    have hp : -(((ε : ℂ) + Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    have hm : -(((ε : ℂ) - Complex.I) * ((Real.exp u * a : ℝ) : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * (((a * Real.cosh v * Real.exp u : ℝ) : ℂ)) := by push_cast; ring
    rw [hp, hm]
    simp only [Complex.ofReal_mul,
      show -ε * (a * Real.cosh v * Real.exp u) = -ε * (a * Real.cosh v) * Real.exp u by ring] at hh ⊢
    linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh)

/-- The dilated physical test has a genuine damped order-cosine representation. -/
theorem complexDilatedKAbelAverage_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v) := by
  unfold complexDilatedKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, dilatedKSourceJoint g a ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (dilatedKSourceJoint_integral_v g a ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, dilatedKSourceJoint g a ν ε (v, u) :=
      (integral_integral_swap (f := fun v u : ℝ => dilatedKSourceJoint g a ν ε (v, u))
        (integrable_dilatedKSourceJoint g hY ha ν hε)).symm
    _ = _ := by
      simp_rw [dilatedKSourceJoint_integral_u g ha]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun v => by dsimp only; ring))

end

end Erdos287.KuznetsovRadial
