module

public import Erdos287.MaassPoincare.VerticalGreen
public import Erdos287.MaassPoincare.HorizontalFourierGreen

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integrableOn_scaled_seed_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => seed n (scaledHeight φ) z * conj (F z)) standardStrip := by
  have hs : Continuous (scaledHeight φ) := by unfold scaledHeight; fun_prop
  exact integrableOn_seed_mul_standardStrip n hs hb
    (fun _ hy => hcut _ (right_ne_zero_of_smul hy)) (Complex.continuous_conj.comp hF)

lemma dirichletDensity_seed_decomposition (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) F z =
      seed n (scaledHeight (fun y => ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y)) z *
        conj (horizontalDerivative F z) +
      seed n (scaledHeight (deriv φ)) z * conj (verticalDerivative F z) := by
  rw [dirichletDensity, coordinateDerivative_seed_one n hφ, coordinateDerivative_seed_I n hφ]
  simp only [scaledHeight, seed, phase, horizontalDerivative, verticalDerivative, Complex.real_smul]
  ring

lemma integral_dirichletDensity_seed_smooth (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, dirichletDensity (seed n φ) F z) =
      (∫ y in Ioi (0 : ℝ), (((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y) *
        conj (heightFourierCoefficient (horizontalDerivative F) n y)) +
      (∫ y in Ioi (0 : ℝ), deriv φ y *
        conj (heightFourierCoefficient (verticalDerivative F) n y)) := by
  have hc : Continuous (fun y => ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y) :=
    continuous_const.mul hφ.continuous
  have hccut : ∀ y, ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_mul hy)
  have hd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hdcut : ∀ y, deriv φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun _ hy => deriv_support_height_interval φ hcut hy
  simp_rw [dirichletDensity_seed_decomposition n hφ]
  rw [integral_add
    (integrableOn_scaled_seed_pairing n hc hF.horizontalDerivative_continuous hb hccut)
    (integrableOn_scaled_seed_pairing n hd hF.verticalDerivative_continuous hb hdcut),
    integral_scaled_seed_pairing n hc hF.horizontalDerivative_continuous hb hccut,
    integral_scaled_seed_pairing n hd hF.verticalDerivative_continuous hb hdcut]

/-- Full Green identity on the actual standard cusp strip against every smooth congruence-invariant
square-integrable test function. Horizontal periodicity and compact-height vertical boundary terms
are evaluated, and every Fubini/integral exchange has absolute-integrability proofs. -/
lemma integral_laplacian_seed_smooth_eq_dirichlet {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, hyperbolicLaplacian (seed n φ) z * conj (F.val z)) =
      ∫ z in standardStrip, dirichletDensity (seed n φ) F.val z := by
  simp_rw [hyperbolicLaplacian_seed]
  rw [integral_seed_pairing_eq_height n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy) F.property.2.1.continuous]
  have hc : Continuous (fun y => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y)) := by
    have hh : Continuous (fun _ : ℝ => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))) := continuous_const
    simpa only [Pi.smul_apply] using! hh.smul hφ.continuous
  have hccut : ∀ y, (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun _ hy => hcut _ (right_ne_zero_of_smul hy)
  have hi0 := integrable_heightFourier_pairing n hc F.property.2.1.continuous hb hccut
  have hi2 := integrable_heightFourier_pairing n (contDiff_iteratedDeriv_two hφ).continuous
    F.property.2.1.continuous hb (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have he : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient F.val n y))) =
      (∫ y in Ioi (0 : ℝ), ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) *
        conj (heightFourierCoefficient F.val n y))) -
      (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F.val n y)) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (heightFourierCoefficient F.val n y)) = _
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  rw [he, heightFourierCoefficient_vertical_green n hφ F.property.2.1 hb hcut,
    sub_neg_eq_add, integral_dirichletDensity_seed_smooth n hφ F.property.2.1 hb hcut]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) *
      conj (heightFourierCoefficient F.val n y) = _
  rw [Complex.real_smul]
  calc
    _ = φ y * (((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) *
      conj (heightFourierCoefficient F.val n y)) := by ring
    _ = _ := by rw [heightFourierCoefficient_horizontal_green n F y hy]; ring

end Erdos287.MaassPoincare
