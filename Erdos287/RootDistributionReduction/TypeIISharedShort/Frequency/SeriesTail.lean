import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_series_tail_norm (f : ℤ → ℂ)
    (hs : Summable (fun h => ‖f h‖)) {H K : ℝ} (hH : 2 ≤ H) (hK : 0 ≤ K)
    (hbound : ∀ h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
      ‖f h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹) :
    ‖(∑' h : ℤ, f h) - ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, f h‖ ≤ K * (4 / H) := by
  let e : {h : ℤ // h ∉ DIPoisson.finiteFrequencies ⌊H⌋₊} ≃
      {h : ℤ // ⌊H⌋₊ < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h => by rw [DIPoisson.mem_finiteFrequencies, not_le])
  have he := e.tsum_eq (fun h => f h.val)
  change (∑' h : {h : ℤ // h ∉ DIPoisson.finiteFrequencies ⌊H⌋₊}, f h.val) =
    ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, f h.val at he
  have hsplit := (hs.of_norm.sum_add_tsum_subtype_compl (DIPoisson.finiteFrequencies ⌊H⌋₊)).symm
  rw [he] at hsplit
  rw [hsplit, add_sub_cancel_left]
  have hsquare : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} => ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ => ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using
        (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ‖f h.val‖ := norm_tsum_le_tsum_norm (hs.subtype _)
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (hs.subtype _).tsum_le_tsum hbound (hsquare.mul_left K)
    _ = K * ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (DITail.real_square_reciprocal_tail hH) hK

end
end Erdos287.PairPrimeMoment
