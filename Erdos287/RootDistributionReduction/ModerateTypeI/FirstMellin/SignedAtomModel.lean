import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GenericClassAtoms
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ClassFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff
  retainedRootCoefficient retainedAuxiliaryRoots typeIFirstPrincipalPhase typeIFirstOuterClassPhase

 def actualFirstFourierRootAtom {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v r h : ℕ) (ε : ℤ) (R₀ H₀ C₀ τ a : ℝ) : ℂ :=
  let F := A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux
  let haux := (combinedBV_auxiliary_data A e N hN
    (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1
  typeIFirstRootClassFourierAtom (retainedAuxiliaryRoots A e aux)
    (fun b : ℕ ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux b haux : ℂ)) F
    (fun (b : ℕ) (α β : ZMod F) ↦
      typeIFirstOuterClassPhase A (preSieveCutoff sieveDimension) e aux b haux d c v ε α β)
    f d c R₀ H₀ C₀ τ a
    (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
    (A.primeSlopes (e (.inl 1)) * F * v) r h

end

end Erdos287.PairPrimeMoment
