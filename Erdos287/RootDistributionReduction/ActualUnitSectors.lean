import Erdos287.RootDistributionReduction.UnitRootSectors
import Erdos287.RootDistributionReduction.AllUnitBZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitRootPairFrequencySum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    unitRootFrequencySum (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ h.2.2.1)
      N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V β
  else 0

def actualUnitRootPairRegularSum (negative : Bool) {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    unitRootRegularSum negative (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ h.2.2.1)
      N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V β
  else 0

theorem actualUnitRootPairFrequencySum_sectors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualUnitRootPairFrequencySum A e N hN f short aux₁ r₁ aux₂ r₂ M V β =
      actualUnitRootPairBZero A e N hN f short aux₁ r₁ aux₂ r₂ M V β +
        actualUnitRootPairRegularSum true A e N hN f short aux₁ r₁ aux₂ r₂ M V β +
          actualUnitRootPairRegularSum false A e N hN f short aux₁ r₁ aux₂ r₂ M V β := by
  classical
  unfold actualUnitRootPairFrequencySum actualUnitRootPairBZero actualUnitRootPairRegularSum
  split_ifs with h
  · letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    exact unitRootFrequencySum_sectors _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [zero_add]

def actualSmoothUnitFrequencySum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualUnitRootPairFrequencySum A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

def actualSmoothUnitRegularSum {n : ℕ} (negative : Bool) (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualUnitRootPairRegularSum negative A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

/-- The exact full finite centered arithmetic functional, with every root
and divisor label, separates into the paid b=0 row and the two native signs. -/
theorem actualSmoothUnitFrequencySum_sectors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualSmoothUnitFrequencySum A e N hN f T V β short M =
      actualSmoothRowBZero A e N hN f T V β short M +
        actualSmoothUnitRegularSum true A e N hN f T V β short M +
          actualSmoothUnitRegularSum false A e N hN f T V β short M := by
  simp only [actualSmoothUnitFrequencySum, actualSmoothRowBZero, actualSmoothUnitRegularSum,
    actualUnitRootPairFrequencySum_sectors, sum_add_distrib]

theorem actualSmoothUnitFrequencySum_sub_regular {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualSmoothUnitFrequencySum A e N hN f T V β short M -
      (actualSmoothUnitRegularSum true A e N hN f T V β short M +
        actualSmoothUnitRegularSum false A e N hN f T V β short M) =
          actualSmoothRowBZero A e N hN f T V β short M := by
  rw [actualSmoothUnitFrequencySum_sectors]
  ring

end

end Erdos287.PairPrimeMoment
