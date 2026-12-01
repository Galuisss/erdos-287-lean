import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 def typeIFirstRootFourierSlice {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (E : Finset ℤ) (v rPhi : ℕ) (M τ : ℝ) : ℂ :=
  ∑ a ∈ S, C a * ∑ h ∈ E,
    (Q : ℂ)⁻¹ * (M : ℂ) * (𝓕 (twistedSchwartzPhi rPhi τ)) (M * ((h : ℝ) / Q)) *
      Kloosterman.reciprocalPhase Q (h * (c a : ℤ)) (v : ZMod Q)

 theorem typeIFirstRootFourierModel_eq_signed_slices {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v rPhi : ℕ) (M τ : ℝ) :
    typeIFirstRootFourierModel S C Q c H v rPhi M τ =
      ∑ negative : Bool, ∑ a ∈ S, C a * ∑ h ∈ Icc 1 ⌊H⌋₊,
        (Q : ℂ)⁻¹ * (M : ℂ) *
          (𝓕 (twistedSchwartzPhi rPhi τ)) (M * ((typeIFirstSignedFrequency negative h : ℝ) / Q)) *
          Kloosterman.reciprocalPhase Q ((typeIFirstSignedFrequency negative h) * (c a : ℤ)) (v : ZMod Q) := by
  classical
  unfold typeIFirstRootFourierModel
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← finiteFrequencies_signed_sum]
  simp only [mul_sum]

end

end Erdos287.PairPrimeMoment
