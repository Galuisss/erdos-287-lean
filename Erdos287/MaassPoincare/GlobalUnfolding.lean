module

public import Erdos287.MaassPoincare.Unfolding
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups Pointwise
open MeasureTheory

/-- Absolute unfolding on an arbitrary actual integration domain. The hypotheses are exactly the
termwise integrability and absolute integrated convergence of the concrete Poincaré summands. -/
lemma integral_series_mul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (D : Set UpperHalfPlane)
    (hint : ∀ q : CuspCoset N, IntegrableOn (fun z => term n φ q z * F z) D)
    (habs : Summable (fun q : CuspCoset N => ∫ z in D, ‖term n φ q z * F z‖)) :
    (∫ z in D, series N n φ z * F z) =
      ∑' q : CuspCoset N, ∫ z in (representative q).val • D, seed n φ z * F z := by
  have hsum := integral_tsum_of_summable_integral_norm hint habs
  calc
    (∫ z in D, series N n φ z * F z) =
        ∫ z in D, ∑' q : CuspCoset N, term n φ q z * F z := by
      congr 1
      funext z
      exact (tsum_mul_right : (∑' q : CuspCoset N, term n φ q z * F z) =
        (∑' q : CuspCoset N, term n φ q z) * F z).symm
    _ = ∑' q : CuspCoset N, ∫ z in D, term n φ q z * F z := hsum.symm
    _ = ∑' q : CuspCoset N, ∫ z in (representative q).val • D, seed n φ z * F z := by
      apply tsum_congr
      intro q
      exact integral_term_mul n φ q F hF D

/-- On compact regions the full infinite unfolded integral follows from the proved local finiteness,
with no extra summability hypotheses. -/
lemma integral_series_mul_compact {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    (∫ z in K, series N n φ z * F z) =
      ∑' q : CuspCoset N, ∫ z in (representative q).val • K, seed n φ z * F z := by
  apply integral_series_mul n φ F hF K
  · intro q
    exact ((term_continuous n hφ q).mul hFc).continuousOn.integrableOn_compact hK
  · apply summable_of_hasFiniteSupport
    change (Function.support (fun q : CuspCoset N => ∫ z in K, ‖term n φ q z * F z‖)).Finite
    apply (finite_terms_on_compact hN n φ hb hcut hK).subset
    intro q hq
    by_contra hn
    apply hq
    change (∫ z in K, ‖term n φ q z * F z‖) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hzero : term n φ q z = 0 := by
      by_contra he
      exact hn ⟨z, he, hz⟩
    simp only [hzero, zero_mul, norm_zero]

end Erdos287.MaassPoincare
