import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GenericClassFourier
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.OuterClass
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Auxiliary
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RowCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

set_option linter.constructorNameAsVariable false

attribute [local irreducible] sieveDimension M26 DICutoff.order
  retainedRootCoefficient actualAuxiliaryRootMass typeIFirstPrincipalPhase typeIFirstOuterClassPhase

 def actualFirstFourierRootClassRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (ε : ℤ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) : ℂ :=
  let F := A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux
  let haux := (combinedBV_auxiliary_data A e N hN
    (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1
  typeIFirstClassFourierSum (retainedAuxiliaryRoots A e aux)
    (fun b : ℕ ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux b haux : ℂ)) F
    (fun (b : ℕ) (α β : ZMod F) ↦
      typeIFirstOuterClassPhase A (preSieveCutoff sieveDimension) e aux b haux d c v ε α β)
    f d R₀ H₀ C₀ τ a R H c
    (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
    (A.primeSlopes (e (.inl 1)) * F * v)


end

end Erdos287.PairPrimeMoment
