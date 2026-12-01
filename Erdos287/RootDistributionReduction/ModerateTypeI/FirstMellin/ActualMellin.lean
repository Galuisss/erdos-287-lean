import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

 def actualUnitSplitLabelFourierModel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi : ℕ) (M τ H : ℝ) (s aux r v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N s aux r then
    letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    typeIFirstRootFourierModel (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (r * s) a h.2.1 h.2.2.2.2.1) H v rPhi M τ
  else 0

 theorem actualUnitSplitLabelFourierModel_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi : ℕ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (s aux r v : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
      actualUnitSplitLabelFourierModel A e N hN f rPhi M (2 * Real.pi * (p.1 - p.2)) H s aux r v)
        (volume.prod volume) := by
  classical
  unfold actualUnitSplitLabelFourierModel
  split_ifs with h
  · letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootFourierModel_integrable _ _ _ _ H v rPhi g₁ g₂ hM
  · apply (integrable_zero (ℝ × ℝ) ℂ (volume.prod volume)).congr
    exact Filter.Eventually.of_forall fun p ↦ by simp only [Pi.zero_apply, mul_zero]

 theorem actualUnitSplitLabelPrincipal_profile_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi : ℕ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (s aux r v : ℕ) (hv : 0 < v) (g₁ g₂ ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ u : ℝ, ψ u = DICutoff.schwartzPhi rPhi (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    actualUnitSplitLabelPrincipal A e N hN f ψ H s aux r v =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
        actualUnitSplitLabelFourierModel A e N hN f rPhi M (2 * Real.pi * (p.1 - p.2)) H s aux r v
          ∂(volume.prod volume) := by
  classical
  unfold actualUnitSplitLabelPrincipal actualUnitSplitLabelFourierModel
  split_ifs with h
  · letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootPrincipal_profile_mellin _ _ _ _ H v rPhi g₁ g₂ ψ hM hv hψ
  · simp only [mul_zero, integral_zero]

end

end Erdos287.PairPrimeMoment
