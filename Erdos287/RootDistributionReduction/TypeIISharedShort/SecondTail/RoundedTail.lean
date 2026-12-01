import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.Physical
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.RoundedScale
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.Monotone

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem sharedShortPhysicalBlock_rounded_tail_M26 {N D C U V W : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 ≤ D) (hDN : D ≤ N) (hC : 1 ≤ C) (hCN : C ≤ N)
    (hU : 1 ≤ U) (hUN : U ≤ N) (hV : 1 ≤ V) (hVN : V ≤ N)
    (hW : 1 ≤ W) (hWN : W ≤ N)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U) (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V)
    (hWs : (Ws.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs Ws Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies (secondHRoundHeight (DITail.height N V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs Ws Cs B h‖ ≤
      N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs Ws B) := by
  rw [sharedShortPhysicalBlock_eq_blockCount]
  have hH := DITail.height_ge_two (X := N) (V := V) (C := C) (D := D)
    (one_lt_of_M26_quarter_le hN).le
  exact typeISecondTail_block_bound_at_M26 hN hD hDN hC hCN hU hUN hV hVN hW hWN
    Us Vs Ws Cs hUs hVs hWs B _ (secondHRoundHeight_bounds (by linarith only [hH])).1

end
end Erdos287.PairPrimeMoment
