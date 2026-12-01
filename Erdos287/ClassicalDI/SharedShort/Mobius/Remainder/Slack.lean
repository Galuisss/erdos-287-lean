import Erdos287.ClassicalDI.SharedShort.Deletion.Coefficients
import Erdos287.RootDistributionReduction.TypeIISharedShort.ShortGcd.Slack

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
theorem typeIIShared_sieve_quotient_weight_norm {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R : Deletion.Generic.Region ι) {z : Deletion.Generic.Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples (R.labelValue z)) (κ : ℂ)
    (hκ : ‖κ‖ ≤ ((d (false, true)).divisors.card : ℝ) * (d (true, true)).divisors.card) :
    ‖κ * sieveTypeIILabelCoefficient A e N hN f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ typeIILabelExponent := by
  have hraw := scaledRootPairLabelCoefficient_norm (H := 10 ^ 18 + 6)
    (J := typeIILabelExponent - 1) A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N hN) f R hz d (Dispersion.abs_markedCoefficients_le_one e N hN) hf
    (by norm_num) (by norm_num [typeIILabelExponent]) (by norm_num [typeIILabelExponent])
  rw [norm_mul]
  apply (mul_le_mul hκ hraw (norm_nonneg _) (by positivity)).trans
  have hs := typeIIShared_quotient_pair_weight_slack d (typeIILabelExponent - 1)
    (fun role => Deletion.Generic.one_le_divisor_card (squarefree_labels_divisor _ d hd role).2.ne_zero)
  simpa only [Nat.sub_add_cancel (show 1 ≤ typeIILabelExponent by norm_num [typeIILabelExponent])] using hs
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
