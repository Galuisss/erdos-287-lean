import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalAtom
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootAtomCongruence

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 theorem typeIFirstRootFourierAtom_canonical {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (f : ArithmeticFunction ℂ) (aux r s v order : ℕ) (M τ : ℝ) (h : ℤ)
    [NeZero (r * s)]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * s)))]
    (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : (r * s).Coprime (preSieveModulus U A.modulus * aux)) :
    typeIFirstRootFourierAtom (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A U e lam f aux r hcop)
      (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * s)))
      (fun a : ℕ ↦ canonicalPrimeResidue A U e aux (r * s) a hcop hmain) v order M τ h =
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        (retainedRootCoefficient A U e lam aux a hcop : ℂ) * squarefreeArithmeticFactor f r *
          typeIFirstCanonicalFourierAtom A U e aux (r * s) a hcop hmain order M τ h v := by
  classical
  let Q := (r * s) * (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)
  letI : NeZero Q := ⟨Nat.mul_ne_zero (NeZero.ne (r * s))
    (NeZero.ne (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))⟩
  have he : A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * s)) = Q := by
    dsimp only [Q]
    ring
  have hh := typeIFirstRootFourierAtom_modulus_congr (retainedAuxiliaryRoots A e aux)
    (retainedRootWFWeight A U e lam f aux r hcop)
    (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * s))) Q he
    (fun a : ℕ ↦ canonicalPrimeResidue A U e aux (r * s) a hcop hmain) v order M τ h
  refine hh.trans ?_
  rfl

end

end Erdos287.PairPrimeMoment
