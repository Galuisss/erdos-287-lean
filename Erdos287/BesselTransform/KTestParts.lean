import Erdos287.BesselTransform.KODE
import Erdos287.BesselTransform.Basic

/-! Exact transfer of six logarithmic derivatives for the actual K integral. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

@[fun_prop] lemma contDiff_ofReal_infty : ContDiff ℝ ∞ (fun r : ℝ ↦ (r : ℂ)) :=
  Complex.ofRealCLM.contDiff

/-- The differential operator adjoint to the logarithmic modified Bessel equation. -/
def kTestOperator (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) ^ 2 * f u - deriv (deriv f) u

lemma kTestOperator_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (kTestOperator f) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ((by fun_prop : ContDiff ℝ ∞ (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2)).mul hf).sub h₂

lemma kTestOperator_compact {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (kTestOperator f) :=
  hf.mul_left.sub hf.deriv.deriv

lemma tsupport_kTestOperator_subset (f : ℝ → ℂ) :
    tsupport (kTestOperator f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro u hu
  by_contra hnot
  have hf0 : f u = 0 := by by_contra he; exact hnot (subset_tsupport f he)
  have hd2 : deriv (deriv f) u = 0 :=
    deriv_of_notMem_tsupport (fun he ↦ hnot (tsupport_deriv_subset he))
  exact hu (by simp [kTestOperator, hf0, hd2])

lemma continuous_kLog (y : ℝ) : Continuous (kLog y) :=
  continuous_iff_continuousAt.mpr (fun u ↦ (hasDerivAt_kLog y u).continuousAt)

lemma continuous_kLogDeriv (y : ℝ) : Continuous (kLogDeriv y) :=
  continuous_iff_continuousAt.mpr (fun u ↦ (hasDerivAt_kLogDeriv y u).continuousAt)

lemma continuous_kLogSecond (y : ℝ) :
    Continuous (fun u : ℝ ↦ (Real.exp u ^ 2 - y ^ 2) * kLog y u) := by
  exact ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp u ^ 2 - y ^ 2))).mul (continuous_kLog y)

lemma integrable_mul_compact {F f : ℝ → ℂ} (hF : Continuous F)
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (fun u ↦ F u * f u) :=
  (hF.mul hf).integrable_of_hasCompactSupport hc.mul_left

/-- Two integrations by parts against the actual logarithmic K function. -/
theorem kLog_two_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (y : ℝ) :
    (∫ u : ℝ, (kLog y u : ℂ) * deriv (deriv f) u) =
      ∫ u : ℝ, (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ) * f u := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hφ : Continuous (fun u : ℝ ↦ (kLog y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLog y)
  have hφ₁ : Continuous (fun u : ℝ ↦ (kLogDeriv y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLogDeriv y)
  have hφ₂ : Continuous (fun u : ℝ ↦ (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_kLogSecond y)
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ ↦ (hasDerivAt_kLog y u).ofReal_comp)
    (fun u _ ↦ (hf₁.differentiable (by simp) u).hasDerivAt)
    (integrable_mul_compact hφ hf₂.continuous hc.deriv.deriv)
    (integrable_mul_compact hφ₁ hf₁.continuous hc.deriv)
    (integrable_mul_compact hφ hf₁.continuous hc.deriv)
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ ↦ (hasDerivAt_kLogDeriv y u).ofReal_comp)
    (fun u _ ↦ (hf.differentiable (by simp) u).hasDerivAt)
    (integrable_mul_compact hφ₁ hf₁.continuous hc.deriv)
    (integrable_mul_compact hφ₂ hf.continuous hc)
    (integrable_mul_compact hφ₁ hf.continuous hc)
  change (∫ u : ℝ, (kLog y u : ℂ) * deriv (deriv f) u) =
    -(∫ u : ℝ, (kLogDeriv y u : ℂ) * deriv f u) at h₁
  change (∫ u : ℝ, (kLogDeriv y u : ℂ) * deriv f u) =
    -(∫ u : ℝ, (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ) * f u) at h₂
  rw [h₂, neg_neg] at h₁
  exact h₁

/-- The actual imaginary-order K transform pairing, before its DI normalization. -/
def kTestIntegral (y : ℝ) (f : ℝ → ℂ) : ℂ := ∫ u : ℝ, (kLog y u : ℂ) * f u

/-- The Bessel equation transfers two logarithmic derivatives to the compact test. -/
theorem kTestIntegral_operator {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (y : ℝ) :
    (y : ℂ) ^ 2 * kTestIntegral y f = kTestIntegral y (kTestOperator f) := by
  have hf₁ := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  have hφ : Continuous (fun u : ℝ ↦ (kLog y u : ℂ)) := Complex.continuous_ofReal.comp (continuous_kLog y)
  have hφ₂ : Continuous (fun u : ℝ ↦ (((Real.exp u ^ 2 - y ^ 2) * kLog y u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_kLogSecond y)
  have hE : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2 * f u) := (by fun_prop : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2)).mul hf.continuous
  have hEc : HasCompactSupport (fun u : ℝ ↦ (Real.exp u : ℂ) ^ 2 * f u) := hc.mul_left
  symm
  unfold kTestIntegral kTestOperator
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_compact hφ hE hEc)
      (integrable_mul_compact hφ hf₂.continuous hc.deriv.deriv), kLog_two_parts hf hc y,
    ← integral_sub (integrable_mul_compact hφ hE hEc) (integrable_mul_compact hφ₂ hf.continuous hc)]
  calc
    _ = ∫ u : ℝ, (y : ℂ) ^ 2 * ((kLog y u : ℂ) * f u) := by
      congr 1
      funext u
      push_cast
      ring
    _ = _ := integral_const_mul _ _

/-- Six exact integrations by parts, with every differentiated K input proved above. -/
theorem kTestIntegral_three_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {y : ℝ} (hy : y ≠ 0) :
    kTestIntegral y f = (y : ℂ)⁻¹ ^ 6 *
      kTestIntegral y (kTestOperator (kTestOperator (kTestOperator f))) := by
  have h₀ := kTestIntegral_operator hf hc y
  have h₁ := kTestIntegral_operator (kTestOperator_smooth hf) (kTestOperator_compact hc) y
  have h₂ := kTestIntegral_operator (kTestOperator_smooth (kTestOperator_smooth hf))
    (kTestOperator_compact (kTestOperator_compact hc)) y
  have he : kTestIntegral y (kTestOperator (kTestOperator (kTestOperator f))) =
      (y : ℂ) ^ 6 * kTestIntegral y f := by
    rw [← h₂, ← h₁, ← h₀]
    ring
  rw [he]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

end
end Erdos287.BesselTransform
