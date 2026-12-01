import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Labels
import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Slack

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
theorem typeIIShared_short_gcd_weighted_label_sum_M26 {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R : Deletion.Generic.Region ι) (hbudget : 2 * (R.exponent + typeIILabelExponent + 1) ≤ sieveDimension)
    (κ : Deletion.Generic.Index → (LabelRole → ℕ) → ℂ)
    (hκ : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖κ z d‖ ≤ ((d (false, true)).divisors.card : ℝ) * (d (true, true)).divisors.card)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hsupport : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      κ z d ≠ 0 → shortQuotientGcdLabelBad R w z d) :
    (∑ z ∈ R.domain, ∑ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖κ z d * sieveTypeIILabelCoefficient A e N hN (f z.2.1) z d‖ * R.indexWeight z) ≤
      8 * R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let L := fun z => squarefreeLabelTuples (R.labelValue z)
  let c := fun z d => κ z d * sieveTypeIILabelCoefficient A e N hN (f z.2.1) z d
  have heq : (∑ z ∈ R.domain, ∑ d ∈ L z, ‖c z d‖ * R.indexWeight z) =
      ∑ z ∈ R.domain, ∑ d ∈ (L z).filter (shortQuotientGcdLabelBad R w z),
        ‖c z d‖ * R.indexWeight z := by
    apply sum_congr rfl
    intro z hz
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hzero : κ z d = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hd, hsupport z hz d hd hne⟩)
    simp only [c, hzero, zero_mul, norm_zero]
  rw [show (∑ z ∈ R.domain, ∑ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖κ z d * sieveTypeIILabelCoefficient A e N hN (f z.2.1) z d‖ * R.indexWeight z) =
      ∑ z ∈ R.domain, ∑ d ∈ L z, ‖c z d‖ * R.indexWeight z from rfl, heq]
  exact R.shortQuotientGcd_label_sum_M26 typeIILabelExponent L
    (fun z hz d hd role => Deletion.squarefree_labels_divisor _ d hd role) c
    (fun z hz d hd => typeIIShared_sieve_quotient_weight_norm A e hN (f z.2.1) (hf z.2.1)
      R hz d hd (κ z d) (hκ z hz d hd)) hw hbudget
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
