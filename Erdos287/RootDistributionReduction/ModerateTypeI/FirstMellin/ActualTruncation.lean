import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootFunctions
import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Actual

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

 def actualUnitSplitLabelCommonTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux r v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N s aux r then
    letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootCommonTruncation (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      ψ Q (fun a ↦ canonicalPrimeResidue A _ e aux (r * s) a h.2.1 h.2.2.2.2.1) H v
  else 0

 def actualUnitSplitLabelPrincipal {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux r v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N s aux r then
    letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    typeIFirstRootPrincipal (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      ψ Q (fun a ↦ canonicalPrimeResidue A _ e aux (r * s) a h.2.1 h.2.2.2.2.1) H v
  else 0


end

end Erdos287.PairPrimeMoment
