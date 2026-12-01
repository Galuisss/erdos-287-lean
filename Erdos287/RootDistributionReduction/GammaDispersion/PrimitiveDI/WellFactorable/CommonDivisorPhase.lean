import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorData

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sharedCommonExpanded_phase (Δ q₁ q₂ r₁ r₂ s m n d dL dR Q : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₁] [NeZero r₂] [NeZero s]
    [NeZero m] [NeZero d] [NeZero dL] [NeZero dR] [NeZero Q]
    (hd : d = dL * dR) (hQ : Q = Δ * q₁ * q₂ * (r₁ * r₂ * s))
    (C a b₁ b₂ m₀ t : ℤ)
    (S : SharedWFFullRootSpec Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n
      ((d : ℤ) * C) a (sharedAuxZeroLift q₁ dR b₁) (sharedAuxZeroLift q₂ dL b₂) ((d : ℤ) * m₀) t)
    (h : ℤ) :
    ZMod.stdAddChar (((h * C : ℤ) : ZMod Q)) =
      sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n
        a (sharedAuxZeroLift q₁ dR b₁) (sharedAuxZeroLift q₂ dL b₂) ((d : ℤ) * m₀) t h := by
  calc
    _ = ZMod.stdAddChar (((h * ((d : ℤ) * C) : ℤ) : ZMod (d * Q))) :=
      (sharedIntegerChar_dilate d Q h C).symm
    _ = ZMod.stdAddChar (((h * ((d : ℤ) * C) : ℤ) :
        ZMod (Δ * (q₁ * dR) * (q₂ * dL) * (r₁ * r₂ * s)))) :=
      integerChar_modulus_eq _ _ (by rw [hQ, hd]; ring) _
    _ = _ := S.phase_eq h

end

end Erdos287.PairPrimeMoment
