module

public import Erdos287.MaassPoincare.PeriodizationEnergy.Pointwise

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

lemma energy_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) : Continuous (energy F) :=
  Complex.continuous_re.comp (dirichletDensity_continuous hF hF)

lemma energy_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    ∀ z, energy F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_cases hx : coordinateDerivative F z 1 = 0
  · by_cases hy : coordinateDerivative F z Complex.I = 0
    · exact False.elim (hz (by simp only [energy_eq, hx, hy, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero]))
    · exact StripEnergyDensity.coordinateDerivative_heightSupport hcut Complex.I z hy
  · exact StripEnergyDensity.coordinateDerivative_heightSupport hcut 1 z hx

lemma energy_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    energy F ((k : ℝ) +ᵥ z) = energy F z := by
  simp only [energy_eq, UpperHalfPlane.vadd_im,
    StripEnergyDensity.coordinateDerivative_periodic hF hper]

lemma energy_integrableOn_strip {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy F) standardStrip := by
  have hc : IntegrableOn (fun z => (energy F z : ℂ)) standardStrip := by
    apply integrableOn_standardStrip_of_height_support (Complex.continuous_ofReal.comp (energy_continuous hF)) hb
    intro z hz
    exact energy_heightSupport hcut z (Complex.ofReal_ne_zero.mp hz)
  apply hc.re.congr
  filter_upwards [] with z
  exact Complex.ofReal_re (energy F z)

lemma energy_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (fun q : CuspCoset N => energy F (cuspRepresentative q • z)).HasFiniteSupport := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact (energy_heightSupport hcut _ hq).1

/-- Full nonnegative Dirichlet unfolding and the actual packing estimate for general smooth
compact-height periodic seeds. -/
lemma energy_periodization_lintegral_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫⁻ z in congruenceDomain N, ENNReal.ofReal (energy (PoincareBound.periodization N F) z)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in standardStrip, ENNReal.ofReal (energy F z) := by
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  have hpoint (z : UpperHalfPlane) : ENNReal.ofReal (energy (PoincareBound.periodization N F) z) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (energy F (cuspRepresentative q • z)) := by
    have hh := ENNReal.ofReal_le_ofReal (energy_periodization_le hN hF hb (fun z hz => (hcut z hz).1) z)
    rwa [ENNReal.ofReal_mul hM, ENNReal.ofReal_tsum_of_nonneg (fun _ => energy_nonneg F _)
      (summable_of_hasFiniteSupport (energy_terms_hasFiniteSupport hN hb hcut z))] at hh
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (energy F (cuspRepresentative q • z)) := lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        PoincareBound.lintegral_periodization _ ((energy_continuous hF).measurable.ennreal_ofReal)]
      intro g z
      obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
      rw [hk, energy_periodic hF hper]

/-- The genuine periodization is bounded in the intrinsic Dirichlet energy norm, with the same
fixed geometric constant as its `L²` bound. All involved energy integrals are absolutely integrable. -/
lemma energy_periodization_integrable_and_integral_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy (PoincareBound.periodization N F)) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, energy (PoincareBound.periodization N F) z) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, energy F z := by
  have hsource := energy_integrableOn_strip hF hb hcut
  have hh := energy_periodization_lintegral_le hN hF hper hb hcut
  have hfinite : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (energy (PoincareBound.periodization N F) z)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsource
      (Filter.Eventually.of_forall (fun _ => energy_nonneg F _))] at hh
    exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  have htarget : IntegrableOn (energy (PoincareBound.periodization N F)) (congruenceDomain N) := by
    refine ⟨(energy_continuous (periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1))).measurable.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖energy (PoincareBound.periodization N F) z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (energy_nonneg _ _)] using hfinite
  refine ⟨htarget, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal htarget
      (Filter.Eventually.of_forall (fun _ => energy_nonneg _ _)),
    ← ofReal_integral_eq_lintegral_ofReal hsource
      (Filter.Eventually.of_forall (fun _ => energy_nonneg F _))] at hh
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg (fun _ => energy_nonneg F _)))).mp hh

end

end Erdos287.MaassPoincare.PeriodizationEnergy
