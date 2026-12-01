import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedAtomModel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff
  retainedRootCoefficient retainedAuxiliaryRoots typeIFirstPrincipalPhase typeIFirstOuterClassPhase

 theorem actualFirstFourierRootClassRow_eq_atoms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (ε : ℤ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) :
    actualFirstFourierRootClassRow A e N hN auxBlock mainBlock aux ha f d c v ε R₀ H₀ C₀ τ a R H =
      ∑ r ∈ R, ∑ h ∈ H,
        actualFirstFourierRootAtom A e N hN auxBlock mainBlock aux ha f d c v r h ε R₀ H₀ C₀ τ a := by
  unfold actualFirstFourierRootClassRow actualFirstFourierRootAtom
  dsimp only
  with_reducible
    exact typeIFirstClassFourierSum_eq_atoms (retainedAuxiliaryRoots A e aux)
      (fun b : ℕ ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux b
        ((combinedBV_auxiliary_data A e N hN
          (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1) : ℂ))
      (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)
      (fun (b : ℕ) (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)) ↦
        typeIFirstOuterClassPhase A (preSieveCutoff sieveDimension) e aux b
          ((combinedBV_auxiliary_data A e N hN
            (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1)
          d c v ε α β)
      f d R₀ H₀ C₀ τ a R H c
      (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
      (A.primeSlopes (e (.inl 1)) *
        (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) * v)

end

end Erdos287.PairPrimeMoment
