import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedWindow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalSmoothingFinite
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Assembly.Windows
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_initial_grid_rounded_sum {E : Type*} [AddCommMonoid E]
    (Ju Jv Jw : ℕ) (F : ℕ+ → ℕ+ → ℤ → E) :
    (∑ u ∈ typeISecondInitialPNats (secondHWindowEnd Ju),
      ∑ v ∈ typeISecondInitialPNats (secondHWindowEnd Jv),
        ∑ w ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0, F u v w) =
      ∑ ju ∈ range (Ju + 1), ∑ jv ∈ range (Jv + 1), ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
        ∑ u ∈ typeISecondWindowPNats (secondHWindowScale ju),
          ∑ v ∈ typeISecondWindowPNats (secondHWindowScale jv),
            ∑ w ∈ sharedShortSignedWindow negative (secondHWindowScale jw), F u v w := by
  calc
    _ = ∑ ju ∈ range (Ju + 1), ∑ u ∈ typeISecondWindowPNats (secondHWindowScale ju),
        ∑ v ∈ typeISecondInitialPNats (secondHWindowEnd Jv),
          ∑ w ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0, F u v w :=
      typeISecondInitialPNats_rounded_sum Ju _
    _ = _ := by
      apply sum_congr rfl
      intro ju hju
      trans ∑ u ∈ typeISecondWindowPNats (secondHWindowScale ju), ∑ jv ∈ range (Jv + 1),
        ∑ v ∈ typeISecondWindowPNats (secondHWindowScale jv),
          ∑ w ∈ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0, F u v w
      · apply sum_congr rfl
        intro u hu
        exact typeISecondInitialPNats_rounded_sum Jv _
      rw [sum_comm]
      apply sum_congr rfl
      intro jv hjv
      calc
        _ = ∑ u ∈ typeISecondWindowPNats (secondHWindowScale ju),
            ∑ v ∈ typeISecondWindowPNats (secondHWindowScale jv),
              ∑ negative : Bool, ∑ jw ∈ range (Jw + 1), ∑ n ∈ frequencyWindow (secondHWindowScale jw),
                F u v (typeIFirstSignedFrequency negative n) := by
          apply sum_congr rfl
          intro u hu
          apply sum_congr rfl
          intro v hv
          exact secondHRounded_signed_sum Jw (F u v)
        _ = ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
            ∑ u ∈ typeISecondWindowPNats (secondHWindowScale ju),
              ∑ v ∈ typeISecondWindowPNats (secondHWindowScale jv),
                ∑ n ∈ frequencyWindow (secondHWindowScale jw), F u v (typeIFirstSignedFrequency negative n) :=
          sharedShort_four_sum_swap _ _ _ _ _
        _ = _ := by
          apply sum_congr rfl
          intro negative hnegative
          apply sum_congr rfl
          intro jw hjw
          apply sum_congr rfl
          intro u hu
          apply sum_congr rfl
          intro v hv
          exact (sharedShortSignedWindow_sum negative _ (F u v)).symm

theorem sharedShortPhysicalBlock_initial_rounded (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (Ju Jv Jw : ℕ)
    (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    sharedShortPhysicalBlock ψ g D C (typeISecondInitialPNats (secondHWindowEnd Ju))
      (typeISecondInitialPNats (secondHWindowEnd Jv)) ((DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0) Cs B =
      ∑ ju ∈ range (Ju + 1), ∑ jv ∈ range (Jv + 1), ∑ negative : Bool, ∑ jw ∈ range (Jw + 1),
        sharedShortPhysicalBlock ψ g D C (typeISecondWindowPNats (secondHWindowScale ju))
          (typeISecondWindowPNats (secondHWindowScale jv)) (sharedShortSignedWindow negative (secondHWindowScale jw)) Cs B :=
  sharedShort_initial_grid_rounded_sum Ju Jv Jw _

end
end Erdos287.PairPrimeMoment
