module

public import Erdos287.MaassPoincare.SeedGradient

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma deriv_support_height_interval (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : deriv φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  have hh : Function.support φ ⊆ Icc b B := fun t ht => hcut t ht
  exact (closure_minimal hh isClosed_Icc) (support_deriv_subset hy)

noncomputable def seedEnergyHeight (n : ℤ) (φ ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (y ^ 2 : ℝ) •
    ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) * conj (ψ y) +
      deriv φ y * conj (deriv ψ y))

lemma seedEnergyHeight_continuous (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (seedEnergyHeight n φ ψ) := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hdψ := (contDiff_infty_iff_deriv.mp hψ).2.continuous
  unfold seedEnergyHeight
  fun_prop

lemma seedEnergyHeight_support (n : ℤ) (φ ψ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : seedEnergyHeight n φ ψ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  by_cases hp : φ y = 0
  · by_cases hd : deriv φ y = 0
    · exact False.elim (hy (by simp [seedEnergyHeight, hp, hd]))
    · exact deriv_support_height_interval φ hcut hd
  · exact hcut y hp

lemma dirichletDensity_seed_eq_seedEnergyHeight (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) (seed n ψ) z = seed 0 (seedEnergyHeight n φ ψ) z := by
  rw [dirichletDensity_seed n hφ hψ]
  simp only [seed, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  rfl

/-- Absolute integrability of the actual seed Dirichlet density on the genuine standard cusp strip. -/
lemma integrableOn_dirichletDensity_seed (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (dirichletDensity (seed n φ) (seed n ψ)) standardStrip := by
  have hi := integrableOn_seed_mul_standardStrip 0 (seedEnergyHeight_continuous n hφ hψ) hb
    (fun y hy => seedEnergyHeight_support n φ ψ hcut hy) (continuous_const (y := (1 : ℂ)))
  simpa only [mul_one, ← dirichletDensity_seed_eq_seedEnergyHeight n hφ hψ] using hi

/-- The actual hyperbolic Dirichlet integral on the width-one cylinder equals the explicit
one-dimensional Fourier-height energy. -/
lemma integral_dirichletDensity_seed (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, dirichletDensity (seed n φ) (seed n ψ) z) = heightEnergy n φ ψ := by
  have he : (∫ z in standardStrip, dirichletDensity (seed n φ) (seed n ψ) z) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • seedEnergyHeight n φ ψ y := by
    simp_rw [dirichletDensity_seed_eq_seedEnergyHeight n hφ hψ]
    have hh := integral_seed_pairing_eq_height 0 (seedEnergyHeight_continuous n hφ hψ) hb
      (fun y hy => seedEnergyHeight_support n φ ψ hcut hy) (continuous_const (y := (1 : ℂ)))
    simpa only [map_one, mul_one, heightFourierCoefficient, phase, Int.cast_neg, Int.cast_zero,
      neg_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      one_smul] using hh
  rw [he]
  have heq : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • seedEnergyHeight n φ ψ y) =
      ∫ y in Ioi (0 : ℝ), (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) * conj (ψ y) +
        deriv φ y * conj (deriv ψ y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (1 / y ^ 2 : ℝ) • seedEnergyHeight n φ ψ y = _
    unfold seedEnergyHeight
    rw [smul_smul]
    have hy0 : y ≠ 0 := ne_of_gt hy
    simp [hy0]
  rw [heq, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro y hy
    have hyb : y < b := lt_of_le_of_lt (not_lt.mp hy) hb
    have hp : φ y = 0 := by
      by_contra hn
      exact (not_le_of_gt hyb) (hcut y hn).1
    have hd : deriv φ y = 0 := by
      by_contra hn
      exact (not_le_of_gt hyb) (deriv_support_height_interval φ hcut hn).1
    simp [hp, hd]

/-- Exact Green identity for compact-height Fourier seeds on the actual hyperbolic cusp cylinder. -/
lemma integral_laplacian_seed_eq_dirichlet (n : ℤ) {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, hyperbolicLaplacian (seed n φ) z * conj (seed n ψ z)) =
      ∫ z in standardStrip, dirichletDensity (seed n φ) (seed n ψ) z := by
  simp_rw [hyperbolicLaplacian_seed]
  rw [integral_seed_pairing_eq_height n (laplacianHeight_contDiff n hφ).continuous hb
    (fun y hy => laplacianHeight_support n φ hcut hy) (seed_continuous n hψ.continuous)]
  have hh : ∀ y ∈ Ioi (0 : ℝ), heightFourierCoefficient (seed n ψ) n y = ψ y := by
    intro y hy
    rw [heightFourierCoefficient_eq _ _ hy]
    unfold fourierCoefficient
    simpa using integral_seed_phase n n ψ hy
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [hh y hy]),
    laplacianHeight_pairing_eq_energy n hφ hψ hb hcut,
    integral_dirichletDensity_seed n hφ hψ hb hcut]

end Erdos287.MaassPoincare
