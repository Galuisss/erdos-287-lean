import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies
import Erdos287.DIMellin.Columns

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem secondHWindow_frequencyWindow (j : ℕ) :
    secondHWindow j = DIMellin.frequencyWindow (secondHWindowScale j) := rfl

theorem secondHRounded_signed_sum {A : Type*} [AddCommMonoid A] (J : ℕ) (F : ℤ → A) :
    (∑ h ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd J)).erase 0, F h) =
      ∑ negative : Bool, ∑ j ∈ range (J + 1),
        ∑ m ∈ DIMellin.frequencyWindow (secondHWindowScale j), F (typeIFirstSignedFrequency negative m) := by
  rw [← finiteFrequencies_signed_sum]
  apply sum_congr rfl
  intro negative hnegative
  simpa only [secondHWindow_frequencyWindow] using
    secondHWindow_sum J (fun m => F (typeIFirstSignedFrequency negative m))

theorem secondHRounded_scale_bounds {Y : ℝ} (hY : 1 ≤ Y) {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex Y + 1)) :
    1 ≤ secondHWindowScale j ∧ secondHWindowScale j ≤ 3 * Y := by
  refine ⟨secondHWindowScale_one_le j, ?_⟩
  have hi : j ≤ secondHRoundIndex Y := Nat.lt_succ_iff.mp (mem_range.mp hj)
  apply (secondHWindowScale_mono hi).trans
  apply le_trans _ (secondHRoundHeight_bounds hY).2
  change (secondHWindowEnd (secondHRoundIndex Y) : ℝ) / 2 ≤
    (secondHWindowEnd (secondHRoundIndex Y) : ℝ)
  have hh : (0 : ℝ) ≤ secondHWindowEnd (secondHRoundIndex Y) := Nat.cast_nonneg _
  linarith

end
end Erdos287.PairPrimeMoment
