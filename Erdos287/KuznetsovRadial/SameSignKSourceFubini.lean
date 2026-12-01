import Erdos287.KuznetsovRadial.SameSignDampedCosine

/-! Genuine K/source Fubini and the actual damped cosine order transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma shiftedKArgument_re (ε σ x : ℝ) :
    (((ε : ℂ) + (σ : ℂ) * Complex.I) * (x : ℂ)).re = ε * x := by simp [Complex.mul_re]

lemma norm_shiftedComplexKIntegrand_le (ν : ℂ) (ε σ x v : ℝ) :
    ‖complexKIntegrand ν (((ε : ℂ) + (σ : ℂ) * Complex.I) * (x : ℂ)) v‖ ≤
      SpectralKernel.integrand ν.re (ε * x) v := by
  rw [norm_complexKIntegrand, shiftedKArgument_re]
  exact norm_kIntegrand_le _ _ _

def complexKSourceJoint {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  (complexKIntegrand ν (((ε : ℂ) + Complex.I) * (Real.exp p.2 : ℂ)) p.1 +
    complexKIntegrand ν (((ε : ℂ) - Complex.I) * (Real.exp p.2 : ℂ)) p.1) * g.profile p.2

lemma norm_complexKSourceJoint_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    ‖complexKSourceJoint g ν ε p‖ ≤
      (2 * SpectralKernel.integrand ν.re (ε * (Real.exp (-10) / Y)) p.1) * ‖g.profile p.2‖ := by
  by_cases hu : g.profile p.2 = 0
  · simp only [complexKSourceJoint, hu, mul_zero, norm_zero, le_refl]
  have hl : Real.exp (-10) / Y ≤ Real.exp p.2 := by
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window p.2 hu).1)
  have hheight : SpectralKernel.integrand ν.re (ε * Real.exp p.2) p.1 ≤
      SpectralKernel.integrand ν.re (ε * (Real.exp (-10) / Y)) p.1 := by
    unfold SpectralKernel.integrand
    apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hl hε.le)) (Real.cosh_pos _).le
  have hp := norm_shiftedComplexKIntegrand_le ν ε 1 (Real.exp p.2) p.1
  have hm := norm_shiftedComplexKIntegrand_le ν ε (-1) (Real.exp p.2) p.1
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [complexKSourceJoint, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (hp.trans hheight) (hm.trans hheight)).trans_eq (by ring))

lemma integrable_complexKSourceJoint {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (complexKSourceJoint g ν ε) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  have hl : 0 < ε * (Real.exp (-10) / Y) := by positivity
  have hc : Continuous (complexKSourceJoint g ν ε) := by
    unfold complexKSourceJoint complexKIntegrand
    have hg := g.smooth.continuous
    fun_prop
  exact (((SpectralKernel.integrable_integrand ν.re hl).const_mul 2).mul_prod g.integrable.norm).mono'
    hc.aestronglyMeasurable (Eventually.of_forall (norm_complexKSourceJoint_le g hY ν hε))

lemma complexKSourceJoint_integral_v {Y : ℝ} (g : LogTest Y) (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u)) =
      (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
        complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u := by
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε 1 (Real.exp u), Complex.ofReal_one, one_mul] using
      mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simpa only [← shiftedKArgument_re ε (-1) (Real.exp u), Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, ← sub_eq_add_neg] using mul_pos hε (Real.exp_pos u)
  simp only [complexKSourceJoint, Prod.fst, Prod.snd]
  rw [integral_mul_const, integral_add (integrable_complexKIntegrand ν hp) (integrable_complexKIntegrand ν hm)]
  rfl

lemma complexKSourceJoint_integral_u {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε v : ℝ) :
    (∫ u : ℝ, complexKSourceJoint g ν ε (v, u)) =
      2 * Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  rw [physicalDampedCosine_logIntegral, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [complexKSourceJoint, complexKIntegrand]
  have hh := dampedCosine_exp_pair ε (Real.cosh v * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : -(((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) + Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : -(((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)) * (Real.cosh v : ℂ) =
      -((ε : ℂ) - Complex.I) * ((Real.cosh v : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul,
    show -ε * (Real.cosh v * Real.exp u) = -ε * Real.cosh v * Real.exp u by ring] at hh ⊢
  linear_combination (2 * Complex.cosh (ν * (v : ℂ)) * g.profile u) * hh

/-- The genuine two-K Abel average is the actual damped order-cosine transform of the source. -/
theorem complexKAbelAverage_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ν : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    complexKAbelAverage g ν ε = 2 * ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v) := by
  unfold complexKAbelAverage
  calc
    _ = ∫ u : ℝ, ∫ v : ℝ in Ici 0, complexKSourceJoint g ν ε (v, u) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => (complexKSourceJoint_integral_v g ν hε u).symm)
    _ = ∫ v : ℝ in Ici 0, ∫ u : ℝ, complexKSourceJoint g ν ε (v, u) := by
      rw [integral_integral_swap (f := fun v u : ℝ => complexKSourceJoint g ν ε (v, u))
        (integrable_complexKSourceJoint g hY ν hε)]
    _ = _ := by
      simp_rw [complexKSourceJoint_integral_u]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun v => by ring)

end

end Erdos287.KuznetsovRadial
