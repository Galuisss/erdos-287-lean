module

public import Erdos287.MaassPoincare.EnergySupport
public import Erdos287.PoincareBound.Periodization

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

lemma periodization_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N) (F : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    (fun q : CuspCoset N => F (cuspRepresentative q • z)).HasFiniteSupport := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact hcut _ hq

lemma periodization_sub {N : ℕ} (hN : 0 < N) (F G : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hF : ∀ z, F z ≠ 0 → b ≤ z.im)
    (hG : ∀ z, G z ≠ 0 → b ≤ z.im) :
    PoincareBound.periodization N (F - G) =
      PoincareBound.periodization N F - PoincareBound.periodization N G := by
  funext z
  exact (summable_of_hasFiniteSupport (periodization_terms_hasFiniteSupport hN F hb hF z)).tsum_sub
    (summable_of_hasFiniteSupport (periodization_terms_hasFiniteSupport hN G hb hG z))

/-- The actual cusp periodization is bounded on differences of genuine compact-height seeds.
The output norm is measured on the proved congruence fundamental domain, with its true hyperbolic
area and the exact geometric multiplicity constant. -/
lemma periodization_difference_integral_norm_sq_le {N : ℕ} (hN : 0 < N)
    {F G : UpperHalfPlane → ℂ} (hFc : Continuous F) (hGc : Continuous G)
    (hFi : ∀ (h : effectiveInfinity N) z, F (h • z) = F z)
    (hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z)
    {b B : ℝ} (hb : 0 < b)
    (hFcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGcut : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hFLp : MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)))
    (hGLp : MemLp (PoincareBound.periodization N G) 2 (volume.restrict (congruenceDomain N))) :
    (∫ z in congruenceDomain N,
      ‖PoincareBound.periodization N F z - PoincareBound.periodization N G z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, ‖F z - G z‖ ^ 2 := by
  have hcut : ∀ z, (F - G) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · apply hGcut z
      intro hGz
      exact hz (by simp only [Pi.sub_apply, hFz, hGz, sub_self])
    · exact hFcut z hFz
  have hs := PoincareBound.periodization_lintegral_sq_le hN (hFc.sub hGc).measurable
    (fun h z => by simp only [Pi.sub_apply, hFi, hGi]) hb (fun z hz => (hcut z hz).1)
  rw [periodization_sub hN F G hb (fun z hz => (hFcut z hz).1) (fun z hz => (hGcut z hz).1)] at hs
  simp only [Pi.sub_apply] at hs
  have hleft : IntegrableOn (fun z => ‖PoincareBound.periodization N F z -
      PoincareBound.periodization N G z‖ ^ 2) (congruenceDomain N) := by
    simpa only [IntegrableOn, Pi.sub_apply] using!
      (memLp_two_iff_integrable_sq_norm (hFLp.sub hGLp).aestronglyMeasurable).mp (hFLp.sub hGLp)
  have hright : IntegrableOn (fun z => ‖F z - G z‖ ^ 2) standardStrip := by
    have hc : Continuous (fun z => ‖F z - G z‖ ^ 2) := by
      simpa only [Pi.sub_apply, Pi.pow_apply] using! (hFc.sub hGc).norm.pow 2
    have hi : IntegrableOn (fun z => ((‖F z - G z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
      apply integrableOn_standardStrip_of_height_support (f := fun z => ((‖F z - G z‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hc) hb
      intro z hz
      apply hcut z
      intro hzero
      change F z - G z = 0 at hzero
      exact hz (by simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero])
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re
  rw [← ofReal_integral_eq_lintegral_ofReal hleft (Filter.Eventually.of_forall (fun z => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hright (Filter.Eventually.of_forall (fun z => sq_nonneg _))] at hs
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg (fun _ => sq_nonneg _)))).mp hs

end Erdos287.MaassPoincare
