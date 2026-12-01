import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedCoefficient
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical

def sharedShortSignedWindow (negative : Bool) (Q : ℝ) : Finset ℤ :=
  (frequencyWindow Q).image (typeIFirstSignedFrequency negative)

theorem sharedShortSignedWindow_sum {E : Type*} [AddCommMonoid E]
    (negative : Bool) (Q : ℝ) (F : ℤ → E) :
    (∑ w ∈ sharedShortSignedWindow negative Q, F w) =
      ∑ n ∈ frequencyWindow Q, F (typeIFirstSignedFrequency negative n) := by
  unfold sharedShortSignedWindow
  exact sum_image (fun _ _ _ _ h ↦ sharedShortSignedFrequency_injective negative h)

theorem sharedShortSignedWindow_ne_zero (negative : Bool) (Q : ℝ) (w : ℤ)
    (hw : w ∈ sharedShortSignedWindow negative Q) : w ≠ 0 := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
  have hn0 := (frequencyWindow_pos hn).ne'
  cases negative <;> simp only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
    neg_ne_zero, ne_eq, Int.natCast_eq_zero, hn0, not_false_eq_true]

theorem sharedShortSignedWindow_bounds (negative : Bool) {Q : ℝ} (hQ : 0 ≤ Q) (w : ℤ)
    (hw : w ∈ sharedShortSignedWindow negative Q) : Q ≤ (w.natAbs : ℝ) ∧ (w.natAbs : ℝ) ≤ 2 * Q := by
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
  have he := frequencyWindow_bounds hQ hn
  cases negative <;> simpa only [typeIFirstSignedFrequency, Bool.false_eq_true, ite_false, ite_true,
    Int.natAbs_neg, Int.natAbs_natCast] using he

theorem sharedShortSignedWindow_card (negative : Bool) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((sharedShortSignedWindow negative Q).card : ℝ) ≤ 2 * Q :=
  (Nat.cast_le.mpr card_image_le).trans (frequencyWindow_card hQ)

end
end Erdos287.PairPrimeMoment
