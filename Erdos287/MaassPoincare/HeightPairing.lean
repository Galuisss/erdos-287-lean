module

public import Erdos287.MaassPoincare.CoordinateIntegration
public import Erdos287.MaassPoincare.FourierExpansion

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

/-- The same actual horizontal Fourier integral, defined for all real heights to support outer
Lebesgue integration; positive heights agree with `fourierCoefficient`. -/
def heightFourierCoefficient (F : UpperHalfPlane → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-m) x

lemma heightFourierCoefficient_eq (F : UpperHalfPlane → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F m y = fourierCoefficient F m hy := by
  unfold heightFourierCoefficient fourierCoefficient
  congr 1
  funext x
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

lemma phase_conj (n : ℤ) (x : ℝ) : conj (phase n x) = phase (-n) x := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [h2]

lemma seed_ofComplex_horocycle (n : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) = φ y * phase n x := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

lemma integral_seed_pairing_horizontal (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      (seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)))) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  rw [integral_smul]
  have he (x : ℝ) :
      seed n φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
        φ y * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    rw [seed_ofComplex_horocycle n φ hy, map_mul, phase_conj]
    simp only [neg_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_conj, integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

lemma integral_seed_pairing_eq_height (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    (∫ z in standardStrip, seed n φ z * conj (F z)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  have hcont : Continuous (fun z => conj (F z)) := Complex.continuous_conj.comp hF
  have hi : IntegrableOn (fun z => seed n φ z * conj (F z)) standardStrip :=
    integrableOn_seed_mul_standardStrip n hφ hb hcut hcont
  rw [integral_standardStrip_eq_iterated hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact integral_seed_pairing_horizontal n φ F hy

lemma integrable_height_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    IntegrableOn (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (heightFourierCoefficient F n y))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun z => conj (F z)) := Complex.continuous_conj.comp hF
  have hi : IntegrableOn (fun z => seed n φ z * conj (F z)) standardStrip :=
    integrableOn_seed_mul_standardStrip n hφ hb hcut hcont
  have hh : IntegrableOn (fun y => ∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => seed n φ z * conj (F z)) (x, y)) (Ioi (0 : ℝ)) :=
    (integrable_coordinateAreaIntegrand hi).integral_prod_right
  apply IntegrableOn.congr_fun hh _ measurableSet_Ioi
  intro y hy
  exact integral_seed_pairing_horizontal n φ F hy

/-- The genuine quotient Hilbert inner product as the actual height pairing of Fourier coefficients. -/
lemma poincareL2_inner_eq_height {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (series N m ψ) n y)) := by
  rw [poincareL2_inner_unfold hN n m hφ hψ hb hc hφcut hψcut]
  exact integral_seed_pairing_eq_height n hφ hb hφcut
    (series_continuous hN m hψ hc (fun y hy => (hψcut y hy).1))

end

end Erdos287.MaassPoincare
