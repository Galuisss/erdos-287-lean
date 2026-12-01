import Erdos287.BesselTransform.Basic

/-! Four exact integrations by parts for compact logarithmic test profiles. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

/-- The actual Fourier–Laplace integral of a logarithmic test derivative. -/
def laplaceMoment {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u

lemma laplaceMoment_integrable {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u) := by
  have hc : Continuous (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) := by fun_prop
  have hf := ContDiff.continuous_iteratedDeriv j g.smooth (by simp)
  have hs : HasCompactSupport (fun u : ℝ ↦ iteratedDeriv j g.profile u) :=
    g.iteratedDeriv_compact j
  exact (hc.mul hf).integrable_of_hasCompactSupport hs.mul_left

lemma hasDerivAt_exp_linear (z : ℂ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) (z * Complex.exp (z * (u : ℂ))) u := by
  convert! ((hasDerivAt_id u).ofReal_comp.const_mul z).cexp using 1
  simp [mul_comm]

lemma LogTest.hasDerivAt_iteratedDeriv {Y : ℝ} (g : LogTest Y) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u)
      (iteratedDeriv (j + 1) g.profile u) u := by
  have hd := (ContDiff.differentiable_iteratedDeriv j g.smooth (by exact_mod_cast ENat.natCast_lt_top j) u).hasDerivAt
  rw [iteratedDeriv_succ]
  convert! hd using 1

/-- Integration by parts is applied to genuine integrable products, with compact test factors. -/
theorem laplaceMoment_succ {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    laplaceMoment g (j + 1) z = -z * laplaceMoment g j z := by
  have hu : ∀ u ∈ tsupport (fun u : ℝ ↦ iteratedDeriv j g.profile u),
      HasDerivAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ)))
        (z * Complex.exp (z * (u : ℂ))) u := fun u _ ↦ hasDerivAt_exp_linear z u
  have hv : ∀ u ∈ tsupport (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))),
      HasDerivAt (fun u : ℝ ↦ iteratedDeriv j g.profile u)
        (iteratedDeriv (j + 1) g.profile u) u :=
    fun u _ ↦ g.hasDerivAt_iteratedDeriv j u
  have hmul : Integrable (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) *
      iteratedDeriv j g.profile u) := by
    convert! (laplaceMoment_integrable g j z).const_mul z using 1
    funext u
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (laplaceMoment_integrable g (j + 1) z) hmul (laplaceMoment_integrable g j z)
  change laplaceMoment g (j + 1) z = -∫ u : ℝ,
    (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u at h
  rw [show (fun u : ℝ ↦ (z * Complex.exp (z * (u : ℂ))) * iteratedDeriv j g.profile u) =
    (fun u : ℝ ↦ z * (Complex.exp (z * (u : ℂ)) * iteratedDeriv j g.profile u)) by
      funext u; ring, integral_const_mul] at h
  simpa only [laplaceMoment, neg_mul] using h

lemma laplaceMoment_eq_power {Y : ℝ} (g : LogTest Y) (j : ℕ) (z : ℂ) :
    laplaceMoment g j z = (-z) ^ j * laplaceMoment g 0 z := by
  induction j with
  | zero => simp
  | succ j ih => rw [laplaceMoment_succ, ih, pow_succ]; ring

/-- Four exact logarithmic integrations by parts; no decay is assumed. -/
theorem laplaceMoment_four {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z ≠ 0) :
    laplaceMoment g 0 z = z⁻¹ ^ 4 * laplaceMoment g 4 z := by
  rw [laplaceMoment_eq_power g 4 z, neg_pow]
  norm_num
  field_simp [hz]

end
end Erdos287.BesselTransform
