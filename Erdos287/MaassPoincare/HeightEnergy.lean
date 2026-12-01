module

public import Erdos287.MaassPoincare.MobiusCovariance
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma hasCompactSupport_of_height_interval {φ : ℝ → ℂ} {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : HasCompactSupport φ := by
  apply HasCompactSupport.intro isCompact_Icc
  intro y hy
  by_contra hn
  exact hy (hcut y hn)

lemma iteratedDeriv_two_eq (φ : ℝ → ℂ) : iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Genuine integration by parts for a compactly supported smooth height function against any
smooth height function, with absolute integrability of all three products. -/
lemma integral_second_mul_conj {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hcφ : HasCompactSupport φ) :
    (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) =
      -(∫ y : ℝ, deriv φ y * conj (deriv ψ y)) := by
  have hdφ : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have hd2φ := contDiff_iteratedDeriv_two hφ
  have hc2 : HasCompactSupport (iteratedDeriv 2 φ) := by
    rw [iteratedDeriv_two_eq]
    exact hcφ.deriv.deriv
  have h1 : Integrable ((fun y => conj (ψ y)) * iteratedDeriv 2 φ) :=
    ((Complex.continuous_conj.comp hψ.continuous).mul hd2φ.continuous).integrable_of_hasCompactSupport
      hc2.mul_left
  have h2 : Integrable ((fun y => conj (deriv ψ y)) * deriv φ) :=
    ((Complex.continuous_conj.comp hdψ.continuous).mul hdφ.continuous).integrable_of_hasCompactSupport
      hcφ.deriv.mul_left
  have h0 : Integrable ((fun y => conj (ψ y)) * deriv φ) :=
    ((Complex.continuous_conj.comp hψ.continuous).mul hdφ.continuous).integrable_of_hasCompactSupport
      hcφ.deriv.mul_left
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y => conj (ψ y)) (u' := fun y => conj (deriv ψ y))
    (v := deriv φ) (v' := iteratedDeriv 2 φ)
    (fun y _ => (hψ.differentiable (by simp) y).hasDerivAt.star)
    (fun y _ => by
      rw [iteratedDeriv_two_eq]
      exact (hdφ.differentiable (by simp) y).hasDerivAt) h1 h2 h0
  simpa only [mul_comm] using hh

/-- The actual one-dimensional Dirichlet form of the integral Fourier seed. -/
noncomputable def heightEnergy (n : ℤ) (φ ψ : ℝ → ℂ) : ℂ :=
  ∫ y : ℝ, (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) * conj (ψ y) +
    deriv φ y * conj (deriv ψ y)

/-- The genuine `dy/y²` Laplacian pairing equals the Dirichlet energy, with its compact-height
boundary terms evaluated exactly. -/
lemma laplacianHeight_pairing_eq_energy (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (ψ y))) = heightEnergy n φ ψ := by
  have hcφ := hasCompactSupport_of_height_interval hcut
  have hdφ : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have h2 := contDiff_iteratedDeriv_two hφ
  have hc2 : HasCompactSupport (iteratedDeriv 2 φ) := by
    rw [iteratedDeriv_two_eq]
    exact hcφ.deriv.deriv
  have hi0 : Integrable (fun y => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) * conj (ψ y)) :=
    by
      have hs : Continuous (fun y => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y)) :=
        by
          have hconst : Continuous (fun _ : ℝ => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))) := continuous_const
          simpa only [Pi.smul_apply] using! hconst.smul hφ.continuous
      have hc : HasCompactSupport (fun y => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y)) :=
        hcφ.mono' (fun _ hy => subset_tsupport φ (right_ne_zero_of_smul hy))
      exact (hs.mul (Complex.continuous_conj.comp hψ.continuous)).integrable_of_hasCompactSupport
        hc.mul_right
  have hi2 : Integrable (fun y => iteratedDeriv 2 φ y * conj (ψ y)) :=
    (h2.continuous.mul (Complex.continuous_conj.comp hψ.continuous)).integrable_of_hasCompactSupport
      hc2.mul_right
  have hi1 : Integrable (fun y => deriv φ y * conj (deriv ψ y)) :=
    (hdφ.continuous.mul (Complex.continuous_conj.comp hdψ.continuous)).integrable_of_hasCompactSupport
      hcφ.deriv.mul_right
  have he : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (ψ y))) =
      ∫ y in Ioi (0 : ℝ), (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) * conj (ψ y) -
        iteratedDeriv 2 φ y * conj (ψ y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  rw [he, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub hi0 hi2, integral_second_mul_conj hφ hψ hcφ, sub_neg_eq_add,
      ← integral_add hi0 hi1]
    rfl
  · intro y hy
    have hyb : y < b := lt_of_le_of_lt (not_lt.mp hy) hb
    have hz : φ y = 0 := by
      by_contra hn
      exact (not_le_of_gt hyb) (hcut y hn).1
    rw [hz, iteratedDeriv_eq_zero_outside_height_interval 2 φ hcut (Or.inl hyb)]
    simp

lemma heightEnergy_conj (n : ℤ) (φ ψ : ℝ → ℂ) :
    conj (heightEnergy n φ ψ) = heightEnergy n ψ φ := by
  unfold heightEnergy
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Positivity of the genuine Fourier-seed Dirichlet energy. -/
lemma heightEnergy_self_re_nonneg (n : ℤ) (φ : ℝ → ℂ) :
    0 ≤ (heightEnergy n φ φ).re := by
  have he : heightEnergy n φ φ =
      ((∫ y : ℝ, (2 * Real.pi * (n : ℝ)) ^ 2 * ‖φ y‖ ^ 2 + ‖deriv φ y‖ ^ 2 : ℝ) : ℂ) := by
    unfold heightEnergy
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [Complex.real_smul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  rw [he, Complex.ofReal_re]
  exact integral_nonneg (fun _ => by positivity)

lemma laplacianHeight_pairing_symmetric (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (ψ y))) =
      conj (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n ψ y * conj (φ y))) := by
  rw [laplacianHeight_pairing_eq_energy n hφ hψ hb hφcut,
    laplacianHeight_pairing_eq_energy n hψ hφ hc hψcut, heightEnergy_conj]

lemma laplacianHeight_pairing_self_re_nonneg (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    0 ≤ (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (φ y))).re := by
  rw [laplacianHeight_pairing_eq_energy n hφ hφ hb hcut]
  exact heightEnergy_self_re_nonneg n φ

end Erdos287.MaassPoincare
