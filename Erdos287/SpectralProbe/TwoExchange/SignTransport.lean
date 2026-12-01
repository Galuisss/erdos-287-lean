import Erdos287.SpectralProbe.SingleExchange.Support
import Erdos287.SpectralProbe.Conjugation
import Erdos287.SpectralProbe.ExchangeBudget.Pointwise
import Erdos287.SpectralProbe.CoefficientFilters

/-! Actual PVM support and coefficient mass under restriction and negative-frequency transport. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

open SingleExchange MaassPoincare Set

set_option backward.isDefEq.respectTransparency false

lemma radialGap_mono {N : ℕ} (hN : 0 < N) (U : ℝ) {I J : Finset ℤ}
    (hnI : ∀ n ∈ I, n ≠ 0) (hnJ : ∀ n ∈ J, n ≠ 0) (hJI : J ⊆ I)
    (hgap : RadialGap hN U I hnI) : RadialGap hN U J hnJ := by
  intro n hn
  exact hgap n (hJI hn)

lemma radialGap_negate {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hgap : RadialGap hN U I hn0) :
    RadialGap hN U (I.image (fun n => -n)) (Conjugation.negate_nonzero I hn0) := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  rw [MaassPoincare.Conjugation.bandRadialCoefficient_conjugate hN U m (hn0 m hm),
    MaassPoincare.Conjugation.surfaceSpectralProjection_conjugate, hgap m hm,
    MaassPoincare.Conjugation.conjugate_zero]

lemma negate_coefficientMass (I : Finset ℤ) (a : ℤ → ℂ) :
    ExchangeBudget.coefficientMass (I.image (fun n => -n)) (fun n => star (a (-n))) =
      ExchangeBudget.coefficientMass I a := by
  classical
  unfold ExchangeBudget.coefficientMass
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [neg_neg, norm_star]
  · intro n hn m hm hnm
    exact neg_injective hnm

lemma coefficientMass_filter_partition (I : Finset ℤ) (a : ℤ → ℂ)
    (p : ℤ → Prop) [DecidablePred p] :
    ExchangeBudget.coefficientMass (I.filter p) a +
        ExchangeBudget.coefficientMass (I.filter (fun n => ¬p n)) a =
      ExchangeBudget.coefficientMass I a := by
  classical
  simp only [ExchangeBudget.coefficientMass, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : p n <;> simp only [hp, not_true_eq_false, not_false_eq_true, ↓reduceIte,
    zero_add, add_zero]

end
end Erdos287.SpectralProbe.TwoExchange
