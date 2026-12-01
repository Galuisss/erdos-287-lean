import Erdos287.RootDistributionReduction.CombinedBV
import Erdos287.RootDistributionReduction.SmoothLabelSupport
import Erdos287.RootDistributionReduction.CanonicalPsiError

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem combinedBVModulus_eq_canonical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (q aux : ℕ) :
    combinedBVModulus A e (q, aux) =
      A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q) := by
  simp only [combinedBVModulus, Nat.mul_assoc]

/-- The true ψ root-class error of the combined modulus, with the actual
signed retained λ coefficient on every fixed auxiliary polynomial root. -/
def combinedBVRootClassError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux : ℕ) (X : ℝ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    let hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    let hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one] using h.2.2.2.2.1
    canonicalRootClassPsiError A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q h.2.1 hmain X
  else 0

theorem combinedBVRootClassError_abs_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ combinedBVPairCarrier A e N hN) (X : ℝ) :
    |combinedBVRootClassError A e N hN p.1 p.2 X| ≤
      actualAuxiliaryRootMass A e N hN p.2 * progressionDiscrepancy X (combinedBVModulus A e p) := by
  classical
  have hmod := combinedBV_modulus_data A e hD hN hp
  letI : NeZero (combinedBVModulus A e p) := ⟨hmod.1.ne'⟩
  by_cases h : actualPoissonLabelGood A e N 1 p.2 p.1
  · have hq : 0 < p.1 := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero p.1 := ⟨hq.ne'⟩
    have hmain : p.1.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * p.2) := by
      simpa only [mul_one] using h.2.2.2.2.1
    have hslope : (A.primeSlopes (e (.inl 1))).Coprime p.1 := by simpa only [mul_one] using h.2.2.2.2.2
    rw [combinedBVRootClassError, dite_eq_left h, actualAuxiliaryRootMass, dite_eq_left h.2.1]
    change |canonicalRootClassPsiError A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) p.2 p.1 h.2.1 hmain X| ≤ _
    have heq : combinedBVModulus A e p = A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * p.2 * p.1) :=
      combinedBVModulus_eq_canonical A e p.1 p.2
    rw [heq]
    exact canonicalRootClassPsiError_abs_le A (preSieveCutoff sieveDimension) e _ p.2 p.1
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.1 hmain hslope X
  · rw [combinedBVRootClassError, dite_eq_right h, abs_zero]
    exact mul_nonneg (actualAuxiliaryRootMass_nonneg A e N hN _) (WeightedBV.progressionDiscrepancy_nonneg X _)

def combinedBVSignedRootError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) (X : ℝ) : ℂ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN, (actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1 *
    (combinedBVRootClassError A e N hN p.1 p.2 X : ℂ)

/-- The complete signed combined-Γ root sum on q≤N^.49 is paid by the concrete
weighted BV theorem, with no additional distribution input. -/
theorem combinedBVSignedRootError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) {X : ℝ} (hNX : N ≤ X) :
    ‖combinedBVSignedRootError A e N hN L R t X‖ ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  apply le_trans _ (combinedBVProgressionError_M26 A e hD hN L R t hNX)
  unfold combinedBVSignedRootError combinedBVProgressionError
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (combinedBVRootClassError_abs_le A e hD hN hp X) (norm_nonneg _)

end

end Erdos287.PairPrimeMoment
