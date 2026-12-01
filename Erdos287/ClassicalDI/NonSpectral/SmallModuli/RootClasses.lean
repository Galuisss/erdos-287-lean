import Erdos287.ClassicalDI.NonSpectral.SmallModuli.Core

namespace Erdos287.ClassicalDI.NonSpectral.SmallModuli

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset
open Erdos287.PairPrimeMoment
open SieveModel Dispersion
open Erdos287.BombieriVinogradov

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem combinedBVModulus_eq_canonical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (q aux : ℕ) :
    combinedBVModulus A e (q, aux) =
      A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) := by
  simp only [combinedBVModulus, Nat.mul_assoc]

/-- The true ψ root-class error of the combined modulus, with the actual
signed retained λ coefficient on every fixed auxiliary polynomial root. -/
def combinedBVRootClassError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux : ℕ) (X : ℝ) : ℝ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    let hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    let hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one, SieveModel.modulus, SieveModel.preCutoff] using h.2.2.2.2.1
    let hcop : aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := by
      simpa only [SieveModel.modulus, SieveModel.preCutoff] using h.2.1
    canonicalRootClassPsiError A (preSieveCutoff sieveDimension) e
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux q hcop hmain X
  else 0

theorem combinedBVRootClassError_abs_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ combinedBVPairCarrier A e N hN) (X : ℝ) :
    |combinedBVRootClassError A e N hN p.1 p.2 X| ≤
      actualAuxiliaryRootMass A e N hN p.2 * progressionDiscrepancy X (combinedBVModulus A e p) := by
  classical
  have hmod := combinedBV_modulus_data A e hD hN hp
  letI : NeZero (combinedBVModulus A e p) := ⟨hmod.1.ne'⟩
  by_cases h : poissonLabelGood A e N 1 p.2 p.1
  · have hq : 0 < p.1 := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero p.1 := ⟨hq.ne'⟩
    have hmain : p.1.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * p.2) := by
      simpa only [mul_one, SieveModel.modulus, SieveModel.preCutoff] using h.2.2.2.2.1
    have hslope : (A.primeSlopes (e (.inl 1))).Coprime p.1 := by simpa only [mul_one] using h.2.2.2.2.2
    have hcop : p.2.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := by
      simpa only [SieveModel.modulus, SieveModel.preCutoff] using h.2.1
    rw [combinedBVRootClassError, dite_eq_left h, actualAuxiliaryRootMass, dite_eq_left hcop]
    change |canonicalRootClassPsiError A (preSieveCutoff sieveDimension) e
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) p.2 p.1 hcop hmain X| ≤ _
    have heq : combinedBVModulus A e p = A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * p.2 * p.1) :=
      combinedBVModulus_eq_canonical A e p.1 p.2
    rw [heq]
    exact canonicalRootClassPsiError_abs_le A (preSieveCutoff sieveDimension) e _ p.2 p.1
      (Nat.pos_of_ne_zero h.1.ne_zero) hcop hmain hslope X
  · rw [combinedBVRootClassError, dite_eq_right h, abs_zero]
    exact mul_nonneg (actualAuxiliaryRootMass_nonneg A e N hN _) (WeightedBV.progressionDiscrepancy_nonneg X _)


def actualCombinedBVSignedRootError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (X : ℝ) : ℂ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN, SieveModel.actualRhoTwoStageCoefficient A e N hN L R p.1 *
    (combinedBVRootClassError A e N hN p.1 p.2 X : ℂ)

theorem actualCombinedBVSignedRootError_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) {X : ℝ} (hNX : N ≤ X) :
    ‖actualCombinedBVSignedRootError A e N hN L R X‖ ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  apply le_trans _ (combinedBVProgressionError_M0 A e hD hN L R hNX)
  unfold actualCombinedBVSignedRootError combinedBVProgressionError
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (combinedBVRootClassError_abs_le A e hD hN hp X) (norm_nonneg _)

end
end Erdos287.ClassicalDI.NonSpectral.SmallModuli
