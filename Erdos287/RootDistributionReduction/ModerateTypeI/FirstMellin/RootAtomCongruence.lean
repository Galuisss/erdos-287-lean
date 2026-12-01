import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootFourierAtoms

namespace Erdos287.PairPrimeMoment

noncomputable section

 theorem typeIFirstRootFourierAtom_modulus_congr {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q q' : ℕ) [NeZero q] [NeZero q'] (he : q = q') (c : ι → ℕ)
    (v order : ℕ) (M τ : ℝ) (h : ℤ) :
    typeIFirstRootFourierAtom S C q c v order M τ h =
      typeIFirstRootFourierAtom S C q' c v order M τ h := by
  subst q'
  rfl

end

end Erdos287.PairPrimeMoment
