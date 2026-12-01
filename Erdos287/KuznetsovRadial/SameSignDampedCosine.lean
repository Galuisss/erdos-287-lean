import Erdos287.KuznetsovRadial.SameSignLaplaceParts
import Erdos287.KuznetsovRadial.SameSignKBoundaryAverage

/-! The concrete compact physical Fourier–Laplace source and its uniform Abel decay. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem physicalSourceLaplace_logIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    physicalSourceLaplace g z = ∫ u : ℝ, Complex.exp (z * (Real.exp u : ℂ)) * g.profile u := by
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero]
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (z * (x : ℂ)) * physicalSourceDensity g x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : ¬0 < x := hx
      simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hx', zero_div, mul_zero]
    _ = ∫ u : ℝ, Real.exp u •
        (Complex.exp (z * (Real.exp u : ℂ)) * physicalSourceDensity g (Real.exp u)) :=
      (integral_comp_exp _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      simp only [physicalSourceDensity, LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp,
        Algebra.smul_def]
      change (Real.exp u : ℂ) * (Complex.exp (z * (Real.exp u : ℂ)) *
        (g.profile u / (Real.exp u : ℂ))) = _
      field_simp

def physicalDampedCosine {Y : ℝ} (g : LogTest Y) (ε q : ℝ) : ℂ :=
  (physicalSourceLaplace g (-((ε : ℂ) + Complex.I) * (q : ℂ)) +
    physicalSourceLaplace g (-((ε : ℂ) - Complex.I) * (q : ℂ))) / 2

lemma dampedCosine_exp_pair (ε q : ℝ) :
    (Complex.exp (-((ε : ℂ) + Complex.I) * (q : ℂ)) +
      Complex.exp (-((ε : ℂ) - Complex.I) * (q : ℂ))) / 2 =
        (Real.exp (-ε * q) : ℂ) * Complex.cos (q : ℂ) := by
  have hp : -((ε : ℂ) + Complex.I) * (q : ℂ) =
      ((-ε * q : ℝ) : ℂ) + -((q : ℂ) * Complex.I) := by push_cast; ring
  have hm : -((ε : ℂ) - Complex.I) * (q : ℂ) =
      ((-ε * q : ℝ) : ℂ) + ((q : ℂ) * Complex.I) := by push_cast; ring
  rw [hp, hm, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
  have hh := exp_pair_eq_two_cos (q : ℂ)
  linear_combination (Real.exp (-ε * q) : ℂ) * hh / 2

theorem physicalDampedCosine_logIntegral {Y : ℝ} (g : LogTest Y) (ε q : ℝ) :
    physicalDampedCosine g ε q = ∫ u : ℝ,
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u := by
  have hi (z : ℂ) : Integrable (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
    have hc : Continuous (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
      have hg := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.mul_left
  rw [physicalDampedCosine, physicalSourceLaplace_logIntegral, physicalSourceLaplace_logIntegral,
    ← integral_add (hi _) (hi _)]
  simp only [div_eq_mul_inv]
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  have hh := dampedCosine_exp_pair ε (q * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : (-((ε : ℂ) + Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) + Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : (-((ε : ℂ) - Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) - Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul, show -ε * (q * Real.exp u) = -ε * q * Real.exp u by ring] at hh ⊢
  linear_combination g.profile u * hh

lemma physicalSourceLaplace_damped_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖physicalSourceLaplace g (-((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ))‖ ≤
      physicalDensitySecondBudget g / q ^ 2 := by
  let z : ℂ := -((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ)
  have hz : z.re ≤ 0 := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hq.le
  have hzi : z.im = -σ * q := by simp [z, Complex.mul_im]
  have hnorm : q ^ 2 ≤ ‖z‖ ^ 2 := by
    have hh := sq_le_sq₀ (abs_nonneg z.im) (norm_nonneg z) |>.mpr (Complex.abs_im_le_norm z)
    rw [sq_abs, hzi, mul_pow, neg_sq, hσ, one_mul] at hh
    exact hh
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  calc
    _ ≤ ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ _ := physicalSourceLaplace_second_bound g hY hz

/-- The physical two-part source has a uniform quadratic bound through the Abel boundary. -/
theorem norm_physicalDampedCosine_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) :
    ‖physicalDampedCosine g ε q‖ ≤ physicalDensitySecondBudget g / q ^ 2 := by
  have hp := physicalSourceLaplace_damped_bound g hY hε hq 1 (by norm_num)
  have hm := physicalSourceLaplace_damped_bound g hY hε hq (-1) (by norm_num)
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [physicalDampedCosine, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm)) (by norm_num)).trans_eq (by ring)

end

end Erdos287.KuznetsovRadial
