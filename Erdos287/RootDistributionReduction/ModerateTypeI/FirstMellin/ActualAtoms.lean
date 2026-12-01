import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualAtomModel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

set_option linter.constructorNameAsVariable false
attribute [local irreducible] sieveDimension M26 DICutoff.order Kloosterman.reciprocalPhase
  preSieveModulus preSieveCutoff retainedRootCoefficient retainedAuxiliaryRoots

 theorem actualUnitSplitLabelFourierModel_signed_atoms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M τ H : ℝ) (s aux r v : ℕ) :
    actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v =
      ∑ negative : Bool, ∑ h ∈ Icc 1 ⌊H⌋₊,
        actualFirstFourierAtom A e N hN f order M τ s aux r v (typeIFirstSignedFrequency negative h) := by
  classical
  unfold actualUnitSplitLabelFourierModel actualFirstFourierAtom
  by_cases hg : actualPoissonLabelGood A e N s aux r
  · simp only [dite_eq_left hg]
    letI : NeZero (r * s) := ⟨hg.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))) :=
      ⟨(canonical_prime_modulus_pos A (preSieveCutoff sieveDimension) e (Nat.pos_of_ne_zero hg.1.ne_zero) hg.2.2.2.1).ne'⟩
    have hcop := hg.2.1
    have hmain := hg.2.2.2.2.1
    with_reducible
      exact typeIFirstRootFourierModel_signed_atoms (retainedAuxiliaryRoots A e aux)
        (retainedRootWFWeight A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r hcop)
        (A.primeSlopes (e (.inl 0)) *
          (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s)))
        (fun a : ℕ ↦ canonicalPrimeResidue A (preSieveCutoff sieveDimension) e aux (r * s) a hcop hmain)
        H v order M τ
  · simp only [dite_eq_right hg, sum_const_zero]

end

end Erdos287.PairPrimeMoment
