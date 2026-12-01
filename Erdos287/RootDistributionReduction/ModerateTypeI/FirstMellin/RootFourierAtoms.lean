import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootSlices

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 def typeIFirstRootFourierAtom {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (v order : ℕ) (M τ : ℝ) (h : ℤ) : ℂ :=
  ∑ a ∈ S, C a *
    ((Q : ℂ)⁻¹ * (M : ℂ) * (𝓕 (twistedSchwartzPhi order τ)) (M * ((h : ℝ) / Q)) *
      Kloosterman.reciprocalPhase Q (h * (c a : ℤ)) (v : ZMod Q))

 theorem typeIFirstRootFourierModel_signed_atoms {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v order : ℕ) (M τ : ℝ) :
    typeIFirstRootFourierModel S C Q c H v order M τ =
      ∑ negative : Bool, ∑ h ∈ Icc 1 ⌊H⌋₊,
        typeIFirstRootFourierAtom S C Q c v order M τ (typeIFirstSignedFrequency negative h) := by
  classical
  rw [typeIFirstRootFourierModel_eq_signed_slices]
  simp only [typeIFirstRootFourierAtom, mul_sum]
  apply sum_congr rfl
  intro negative hn
  exact sum_comm

end

end Erdos287.PairPrimeMoment
