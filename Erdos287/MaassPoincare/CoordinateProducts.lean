module

public import Erdos287.MaassPoincare.HorizontalGreen
public import Erdos287.MaassPoincare.EnergySupport

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def scaledHeight (φ : ℝ → ℂ) (y : ℝ) : ℂ := (y ^ 2 : ℝ) • φ y

def coordinatePairing (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ p.2 * phase n p.1 * conj (F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩))

lemma coordinateAreaIntegrand_scaled_seed (n : ℤ) (φ : ℝ → ℂ)
    (F : UpperHalfPlane → ℂ) (x y : ℝ) (hy : 0 < y) :
    coordinateAreaIntegrand (fun z => seed n (scaledHeight φ) z * conj (F z)) (x, y) =
      coordinatePairing n φ F (x, y) := by
  change (1 / y ^ 2 : ℝ) •
    (seed n (scaledHeight φ) (UpperHalfPlane.ofComplex ⟨x, y⟩) *
      conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩))) = _
  rw [seed_ofComplex_horocycle n (scaledHeight φ) hy]
  have he : scaledHeight φ y * phase n x * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      (y ^ 2 : ℝ) • coordinatePairing n φ F (x, y) := by
    simp only [scaledHeight, coordinatePairing, Complex.real_smul]
    ring
  rw [he, smul_smul]
  simp [ne_of_gt hy]

lemma integrable_coordinatePairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Integrable (coordinatePairing n φ F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hs : Continuous (scaledHeight φ) := by
    unfold scaledHeight
    fun_prop
  have hscut : ∀ y, scaledHeight φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_smul hy)
  have hi := integrableOn_seed_mul_standardStrip n hs hb hscut (Complex.continuous_conj.comp hF)
  have hc := integrable_coordinateAreaIntegrand hi
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hc ⊢
  apply IntegrableOn.congr_fun hc _ (measurableSet_Ico.prod measurableSet_Ioi)
  intro p hp
  exact coordinateAreaIntegrand_scaled_seed n φ F p.1 p.2 hp.2

lemma integral_coordinatePairing_horizontal (n : ℤ) (φ : ℝ → ℂ)
    (F : UpperHalfPlane → ℂ) (y : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, coordinatePairing n φ F (x, y)) =
      φ y * conj (heightFourierCoefficient F n y) := by
  have he (x : ℝ) : coordinatePairing n φ F (x, y) =
      φ y * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    simp only [coordinatePairing, map_mul, phase_conj, neg_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_conj, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

lemma integral_scaled_seed_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, seed n (scaledHeight φ) z * conj (F z)) =
      ∫ y in Ioi (0 : ℝ), φ y * conj (heightFourierCoefficient F n y) := by
  have hs : Continuous (scaledHeight φ) := by unfold scaledHeight; fun_prop
  have hscut : ∀ y, scaledHeight φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_smul hy)
  have hi : IntegrableOn (fun z => seed n (scaledHeight φ) z * conj (F z)) standardStrip := by
    simpa only [Function.comp_def] using
      integrableOn_seed_mul_standardStrip n hs hb hscut (Complex.continuous_conj.comp hF)
  rw [integral_standardStrip_eq_iterated hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have he : (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      (seed n (scaledHeight φ) (UpperHalfPlane.ofComplex ⟨x, y⟩) *
        conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)))) =
      ∫ x in Ico (0 : ℝ) 1, coordinatePairing n φ F (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro x _
    exact coordinateAreaIntegrand_scaled_seed n φ F x y hy
  exact he.trans (integral_coordinatePairing_horizontal n φ F y)

lemma integrable_heightFourier_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => φ y * conj (heightFourierCoefficient F n y)) (Ioi (0 : ℝ)) := by
  have hi := (integrable_coordinatePairing n hφ hF hb hcut).integral_prod_right
  exact hi.congr (Filter.Eventually.of_forall (fun y => integral_coordinatePairing_horizontal n φ F y))

/-- The actual vertical coordinate derivative, retaining its full upper-half-plane definition. -/
def verticalDerivative (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  coordinateDerivative F z Complex.I

lemma CoordinateSmooth.verticalDerivative_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (verticalDerivative F) :=
  hF.coordinateDerivative_continuous.clm_apply continuous_const

lemma verticalDerivative_eq_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y := by
  have hs := (hF (horocyclePoint x y hy)).differentiableAt (by simp)
  have he := vertical_deriv_eq_fderiv hs
  change deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y =
    coordinateDerivative F (horocyclePoint x y hy) Complex.I at he
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  exact he.symm

end

end Erdos287.MaassPoincare
