import Erdos287.WeightedBV.Threshold

/-! Modulus multiplicities and root labels in the weighted prime mean. -/

namespace Erdos287.WeightedBV

open scoped Classical
open _root_.BombieriVinogradov.WeightedBombieriVinogradov
open Erdos287.BombieriVinogradov

theorem residue_error_le_discrepancy (X : ℝ) (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) :
    |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)| ≤
      progressionDiscrepancy X q := by
  exact le_ciSup (Set.finite_range (fun a : (ZMod q)ˣ =>
    |psiProgression ⌊X⌋₊ q (a : ZMod q) - X / (q.totient : ℝ)|)).bddAbove a

/-- A finite root-labelled family pays only its total absolute coefficient at each modulus. -/
theorem root_labelled_error_le_weighted_mean {ι : Type*} (s : Finset ι)
    (q : ι → ℕ) (a : ∀ i, (ZMod (q i))ˣ) (w : ι → ℝ) (h Q : ℕ) (X : ℝ)
    (hq : ∀ i ∈ s, q i ∈ Finset.Icc 1 Q)
    (hw : ∀ r ∈ Finset.Icc 1 Q,
      (∑ i ∈ s.filter (fun i => q i = r), |w i|) ≤ (r.divisors.card : ℝ) ^ h) :
    (∑ i ∈ s, |w i| *
      |psiProgression ⌊X⌋₊ (q i) (a i : ZMod (q i)) - X / ((q i).totient : ℝ)|) ≤
        divisorWeightedMean h X Q := by
  classical
  calc
    _ ≤ ∑ i ∈ s, |w i| * progressionDiscrepancy X (q i) := by
      apply Finset.sum_le_sum
      intro i hi
      let : NeZero (q i) := ⟨by have := (Finset.mem_Icc.mp (hq i hi)).1; omega⟩
      exact mul_le_mul_of_nonneg_left (residue_error_le_discrepancy X (q i) (a i)) (abs_nonneg _)
    _ = ∑ r ∈ Finset.Icc 1 Q, ∑ i ∈ s.filter (fun i => q i = r),
        |w i| * progressionDiscrepancy X (q i) :=
      (Finset.sum_fiberwise_of_maps_to hq _).symm
    _ ≤ ∑ r ∈ Finset.Icc 1 Q, (r.divisors.card : ℝ) ^ h * progressionDiscrepancy X r := by
      apply Finset.sum_le_sum
      intro r hr
      let : NeZero r := ⟨by have := (Finset.mem_Icc.mp hr).1; omega⟩
      calc
        _ = (∑ i ∈ s.filter (fun i => q i = r), |w i|) * progressionDiscrepancy X r := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw r hr) (progressionDiscrepancy_nonneg X r)
    _ = _ := rfl

/-- Root labels, modulus factorizations and signed coefficients share the common explicit start. -/
theorem root_labelled_error_M26 {ι : Type*} (s : Finset ι)
    (q : ι → ℕ) (a : ∀ i, (ZMod (q i))ˣ) (w : ι → ℝ)
    {h : ℕ} (hh : h ≤ 3000000000000000000)
    {X d : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    (hd : bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d))
    (hq : ∀ i ∈ s, q i ∈ Finset.Icc 1 Q)
    (hw : ∀ r ∈ Finset.Icc 1 Q,
      (∑ i ∈ s.filter (fun i => q i = r), |w i|) ≤ (r.divisors.card : ℝ) ^ h) :
    (∑ i ∈ s, |w i| *
      |psiProgression ⌊X⌋₊ (q i) (a i : ZMod (q i)) - X / ((q i).totient : ℝ)|) ≤
        X ^ (1 - d / 4) :=
  (root_labelled_error_le_weighted_mean s q a w h Q X hq hw).trans
    (divisorWeightedMean_M26 hh hX hd hd' Q hQ)

end Erdos287.WeightedBV
