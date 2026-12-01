import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualAtomModel
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalAtom
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalRootAtom

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

set_option linter.constructorNameAsVariable false
attribute [local irreducible] sieveDimension M26 DICutoff.order Kloosterman.reciprocalPhase
  preSieveModulus preSieveCutoff retainedRootCoefficient retainedAuxiliaryRoots

 theorem actualFirstFourierAtom_eq_canonical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M τ : ℝ) (s aux r v : ℕ) (h : ℤ)
    [NeZero (r * s)]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (hg : actualPoissonLabelGood A e N s aux r) :
    actualFirstFourierAtom A e N hN f order M τ s aux r v h =
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a hg.2.1 : ℂ) *
          squarefreeArithmeticFactor f r *
          typeIFirstCanonicalFourierAtom A (preSieveCutoff sieveDimension) e aux (r * s) a
            hg.2.1 hg.2.2.2.2.1 order M τ h v := by
  classical
  unfold actualFirstFourierAtom
  rw [dite_eq_left hg]
  letI : NeZero (A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))) :=
    ⟨(canonical_prime_modulus_pos A (preSieveCutoff sieveDimension) e (Nat.pos_of_ne_zero hg.1.ne_zero) hg.2.2.2.1).ne'⟩
  have hcop := hg.2.1
  have hmain := hg.2.2.2.2.1
  with_reducible
    exact typeIFirstRootFourierAtom_canonical A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
      f aux r s v order M τ h hcop hmain

end

end Erdos287.PairPrimeMoment
