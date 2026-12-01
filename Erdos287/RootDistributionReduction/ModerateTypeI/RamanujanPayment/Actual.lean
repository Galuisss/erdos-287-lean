import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Joint
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.DensityMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitLabelRamanujanCorrection {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux r v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N s aux r then
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    ∑ a ∈ retainedAuxiliaryRoots A e aux,
      retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
        f aux r h.2.1 a *
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        unitRamanujanSchwartzFrequency ψ Q v h
  else 0

theorem actualUnitLabelRamanujanCorrection_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H C : ℝ) (s aux r v : ℕ)
    (hatom : ∀ h : actualPoissonLabelGood A e N s aux r,
      let Q := A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
      letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
      ‖∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        unitRamanujanSchwartzFrequency ψ Q v h‖ ≤ C / Q.totient) :
    ‖actualUnitLabelRamanujanCorrection A e N hN f ψ H s aux r v‖ ≤
      C * actualSplitRootDensityMass A e N hN f s aux r := by
  classical
  unfold actualUnitLabelRamanujanCorrection actualSplitRootDensityMass
  by_cases h : actualPoissonLabelGood A e N s aux r
  · simp only [dite_eq_left h]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          ‖retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
            f aux r h.2.1 a‖ * (C /
              (A.primeSlopes (e (.inl 0)) *
                (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))).totient) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hatom h) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  · simp only [dite_eq_right h, norm_zero, mul_zero]
    exact le_rfl

theorem actualUnitLabelRamanujanCorrection_joint_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (X Z H : ℝ) (s aux r v : ℕ) (hMv : (M : ℝ) * v ≤ Y)
    (hQ : ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s)) : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖actualUnitLabelRamanujanCorrection A e N hN f
      (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v) H s aux r v‖ ≤
      N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) *
        actualSplitRootDensityMass A e N hN f s aux r := by
  apply actualUnitLabelRamanujanCorrection_bound A e N hN f _ H
    (N ^ (30 * typeISmoothingExponent + 20 * DITail.omega))
  intro h
  letI : NeZero (A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))) :=
    ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
  exact unitRamanujanSchwartzFrequency_joint_sum_M26 hN M Y hM hY j i hR X Z v _ hMv hQ H

end

end Erdos287.PairPrimeMoment
