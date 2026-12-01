import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.LowerScale
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_second_rounded_scale_le {H : ℝ} (hH : 1 ≤ H) {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex H + 1)) : secondHWindowScale j ≤ 2 * H := by
  have hi : j ≤ secondHRoundIndex H := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hm : (secondHWindowEnd j : ℝ) ≤ secondHRoundHeight H := by
    exact_mod_cast secondHWindowEnd_mono hi
  have he := (secondHRoundHeight_bounds hH).2
  unfold secondHWindowScale
  linarith only [hm, he, hH]

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_second_rounded_physical_scale_M26 {N D C U v T : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 1 ≤ D)
    (hC : N ^ (1 / 10000 : ℝ) ≤ C) (hv : 1 ≤ v) (hU : 0 < U) (hT : 0 < T)
    (hTL : T ≤ U * v) {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex (DITail.height N v C D) + 1)) :
    100 * Real.exp 6 ≤ v * C * Real.sqrt U /
      (2 * Real.pi * Real.sqrt (secondHWindowScale j * T)) := by
  have hH := DITail.height_ge_two (X := N) (V := v) (C := C) (D := D)
    (one_lt_of_M26_quarter_le hN).le
  exact typeIIShared_second_physical_scale_M26 hN hD hC hv hU
    (zero_lt_one.trans_le (secondHWindowScale_one_le j)) hT
    (typeIIShared_second_rounded_scale_le (by linarith only [hH]) hj) hTL

end
end Erdos287.PairPrimeMoment
