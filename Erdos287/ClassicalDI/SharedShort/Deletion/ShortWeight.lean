import Erdos287.ClassicalDI.SharedShort.Deletion.WeightEnvelope
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ShortWeight

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_short_divisor_pair_weight {ι : Type*} (R : Generic.Region ι) {z : Generic.Index}
    (hz : z ∈ R.domain) (h16 : 16 ≤ R.exponent) :
    (z.2.2.1.divisors.card : ℝ) ^ (8 : ℕ) * (z.2.2.2.divisors.card : ℝ) ^ (8 : ℕ) ≤
      R.indexWeight z := by
  simpa only [Nat.divisors_one, card_singleton, Nat.cast_one, one_pow, Nat.mul_zero, pow_zero, one_mul] using
    region_four_divisor_power_le R hz (u := 1) (H := 0) (one_dvd _) h16 (Nat.zero_le _)

theorem typeIIShared_short_coefficient_pair_weight {ι : Type*} (R : Generic.Region ι) {z : Generic.Index}
    (hz : z ∈ R.domain) (h16 : 16 ≤ R.exponent) (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ n, 0 < n → ‖β n‖ ≤ K * (n.divisors.card : ℝ) ^ (8 : ℕ)) :
    ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K ^ (2 : ℕ) * R.indexWeight z := by
  rw [norm_mul, norm_star]
  calc
    _ ≤ (K * (z.2.2.1.divisors.card : ℝ) ^ (8 : ℕ)) *
        (K * (z.2.2.2.divisors.card : ℝ) ^ (8 : ℕ)) :=
      mul_le_mul (hβ _ (region_column_pos R hz false).2) (hβ _ (region_column_pos R hz true).2)
        (norm_nonneg _) (by positivity)
    _ = K ^ (2 : ℕ) * ((z.2.2.1.divisors.card : ℝ) ^ (8 : ℕ) *
        (z.2.2.2.divisors.card : ℝ) ^ (8 : ℕ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (typeIIShared_short_divisor_pair_weight R hz h16) (sq_nonneg K)

theorem typeIIShared_hb_raw_pair_weight {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ} (hv : 6 ≤ v)
    (hVupper : V ≤ Real.exp (v / 3)) (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    {ι : Type*} (R : Generic.Region ι) {z : Generic.Index} (hz : z ∈ R.domain) (h16 : 16 ≤ R.exponent) :
    ‖hbRawShortColumn U j a box selection z.2.2.1 *
      star (hbRawShortColumn U j a box selection z.2.2.2)‖ ≤
        (2 + v) ^ (16 : ℕ) * R.indexWeight z := by
  have hh := typeIIShared_short_coefficient_pair_weight R hz h16 (hbRawShortColumn U j a box selection)
    (by positivity : 0 ≤ (2 + v) ^ (8 : ℕ))
    (fun n hn => hbRawShortColumn_divisor_envelope hk U j a box selection e hmax hv hVupper hprod n hn)
  simpa only [← pow_mul, show (8 : ℕ) * 2 = 16 by norm_num] using hh


end
end Erdos287.ClassicalDI.SharedShort.Deletion
