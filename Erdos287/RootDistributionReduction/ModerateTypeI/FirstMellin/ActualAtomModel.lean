import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootFourierAtoms

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

set_option linter.constructorNameAsVariable false

attribute [local irreducible] sieveDimension M26 DICutoff.order Kloosterman.reciprocalPhase
  preSieveModulus preSieveCutoff retainedRootCoefficient retainedAuxiliaryRoots

 def actualFirstFourierAtom {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M τ : ℝ) (s aux r v : ℕ) (h : ℤ) : ℂ := by
  classical
  exact if hg : actualPoissonLabelGood A e N s aux r then
    letI : NeZero (r * s) := ⟨hg.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A (preSieveCutoff sieveDimension) e (Nat.pos_of_ne_zero hg.1.ne_zero) hg.2.2.2.1).ne'⟩
    typeIFirstRootFourierAtom (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r hg.2.1)
      Q (fun a ↦ canonicalPrimeResidue A (preSieveCutoff sieveDimension) e aux (r * s) a hg.2.1 hg.2.2.2.2.1) v order M τ h
  else 0

 theorem actualFirstFourierAtom_bad {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M τ : ℝ) (s aux r v : ℕ) (h : ℤ)
    (hg : ¬actualPoissonLabelGood A e N s aux r) :
    actualFirstFourierAtom A e N hN f order M τ s aux r v h = 0 := by
  simp only [actualFirstFourierAtom, dite_eq_right hg]


end

end Erdos287.PairPrimeMoment
