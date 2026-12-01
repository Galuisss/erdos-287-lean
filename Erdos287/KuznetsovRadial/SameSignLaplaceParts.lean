import Erdos287.KuznetsovRadial.SameSignPhysicalDensity
import Erdos287.BesselTransform.FourierParts

/-! Genuine physical integrations by parts, uniform on the closed left Laplace half-plane. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def compactLaplaceMoment (f : ℝ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x

lemma compact_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => exact hc
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

lemma compact_tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma integrable_compactLaplaceMoment {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x) := by
  have hd := ContDiff.continuous_iteratedDeriv j hf (by simp)
  have he : Continuous (fun x : ℝ => Complex.exp (z * (x : ℂ))) := by fun_prop
  exact (he.mul hd).integrable_of_hasCompactSupport (compact_iteratedDeriv hc j).mul_left

lemma hasDerivAt_compact_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  have hd := (ContDiff.differentiable_iteratedDeriv j hf (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt
  simpa only [iteratedDeriv_succ] using hd

theorem compactLaplaceMoment_succ {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (z : ℂ) : compactLaplaceMoment f (j + 1) z = -z * compactLaplaceMoment f j z := by
  have hu : ∀ x ∈ tsupport (iteratedDeriv j f),
      HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
        (z * Complex.exp (z * (x : ℂ))) x := fun x _ => hasDerivAt_exp_linear z x
  have hv : ∀ x ∈ tsupport (fun x : ℝ => Complex.exp (z * (x : ℂ))),
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x :=
    fun x _ => hasDerivAt_compact_iteratedDeriv hf j x
  have hi : Integrable (fun x : ℝ => (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) := by
    convert! (integrable_compactLaplaceMoment hf hc j z).const_mul z using 1
    funext x
    ring
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (integrable_compactLaplaceMoment hf hc (j + 1) z) hi (integrable_compactLaplaceMoment hf hc j z)
  change compactLaplaceMoment f (j + 1) z =
    -(∫ x : ℝ, (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) at hh
  rw [show (fun x : ℝ => (z * Complex.exp (z * (x : ℂ))) * iteratedDeriv j f x) =
    fun x : ℝ => z * (Complex.exp (z * (x : ℂ)) * iteratedDeriv j f x) by funext x; ring,
      integral_const_mul] at hh
  simpa only [compactLaplaceMoment, neg_mul] using hh

lemma compactLaplaceMoment_two {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : ℂ) :
    compactLaplaceMoment f 2 z = z ^ 2 * compactLaplaceMoment f 0 z := by
  rw [show 2 = 1 + 1 by rfl, compactLaplaceMoment_succ hf hc 1 z,
    show 1 = 0 + 1 by rfl, compactLaplaceMoment_succ hf hc 0 z]
  ring

lemma norm_compactLaplaceMoment_left {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hpos : ∀ x ∈ tsupport f, 0 ≤ x) (j : ℕ) {z : ℂ} (hz : z.re ≤ 0) :
    ‖compactLaplaceMoment f j z‖ ≤ ∫ x : ℝ, ‖iteratedDeriv j f x‖ := by
  have hi : Integrable (iteratedDeriv j f) :=
    (ContDiff.continuous_iteratedDeriv j hf (by simp)).integrable_of_hasCompactSupport (compact_iteratedDeriv hc j)
  apply norm_integral_le_of_norm_le hi.norm
  apply Eventually.of_forall
  intro x
  by_cases hx : iteratedDeriv j f x = 0
  · simp only [hx, mul_zero, norm_zero, le_refl]
  have hxp := hpos x (compact_tsupport_iteratedDeriv_subset f j (subset_tsupport _ hx))
  rw [norm_mul, Complex.norm_exp]
  have he : (z * (x : ℂ)).re ≤ 0 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg hz hxp
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr he)

def physicalDensitySecondBudget {Y : ℝ} (g : LogTest Y) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv 2 (physicalSourceDensity g) x‖

def physicalSourceLaplace {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  compactLaplaceMoment (physicalSourceDensity g) 0 z

/-- Two genuine physical integrations by parts give an Abel-uniform order-Fourier majorant. -/
theorem physicalSourceLaplace_second_bound {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {z : ℂ} (hz : z.re ≤ 0) :
    ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ ≤ physicalDensitySecondBudget g := by
  have hh := compactLaplaceMoment_two (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) z
  have hn := congrArg norm hh
  rw [norm_mul, norm_pow] at hn
  rw [physicalSourceLaplace, ← hn]
  exact norm_compactLaplaceMoment_left (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) (fun x hx => tsupport_physicalSourceDensity_nonneg g hx) 2 hz

end

end Erdos287.KuznetsovRadial
