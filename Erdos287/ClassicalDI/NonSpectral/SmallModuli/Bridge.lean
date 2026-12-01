import Erdos287.ClassicalDI.NonSpectral.SmallModuli.Abel
import Erdos287.ClassicalDI.NonSpectral.Centering
import Erdos287.ClassicalDI.NonSpectral.Principal.Definitions
import Erdos287.RootDistributionReduction.CombinedBVConnection

namespace Erdos287.ClassicalDI.NonSpectral.SmallModuli

noncomputable section

open Finset SinglePrimeMoment
open Erdos287.PairPrimeMoment
open SieveModel Dispersion

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalRetainedPrefixError_eq_filtered_windows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ) :
    Dispersion.canonicalRetainedPrefixError A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q X Y =
      ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN,
        (Dispersion.actualCanonicalPsiWindow A e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y : ℂ) := by
  classical
  unfold Dispersion.canonicalRetainedPrefixError combinedBVAuxiliaryLabels
  rw [sum_filter]
  apply sum_congr rfl
  intro aux haux
  split_ifs with hgood
  · rfl
  · have hb : ¬poissonLabelGood A e N 1 aux q := by
      intro hg
      exact hgood ⟨hg.1, hg.2.1⟩
    simp only [Dispersion.actualCanonicalPsiWindow, dif_neg hb, Complex.ofReal_zero]

theorem actualCanonicalPsiWindow_eq_sub {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ) (hXY : X ≤ Y) :
    Dispersion.actualCanonicalPsiWindow A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y =
      combinedBVRootClassError A e N hN q aux Y - combinedBVRootClassError A e N hN q aux X := by
  classical
  unfold Dispersion.actualCanonicalPsiWindow combinedBVRootClassError
  split_ifs with h
  · have hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    exact canonicalRootClassPsiWindow_eq_sub _ _ _ _ _ _ _ _ X Y hXY
  · exact (sub_zero 0).symm

def canonicalGammaSmallPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrefixError A e N hN L (Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊) (SieveModel.actualRhoTwoStageCoefficient A e N hN L R) t

theorem canonicalGammaSmallPrefixError_eq_combined {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) (ht : A.primeForm (e (.inl 0)) L ≤ t) :
    canonicalGammaSmallPrefixError A e N hN L R t =
      actualCombinedBVSignedRootError A e N hN L R t -
        actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) L) := by
  unfold canonicalGammaSmallPrefixError canonicalWeightedPrefixError
  simp_rw [canonicalRetainedPrefixError_eq_filtered_windows A e N hN]
  unfold actualCombinedBVSignedRootError combinedBVPairCarrier
  simp only [sum_product, actualCanonicalPsiWindow_eq_sub A e N hN _ _ _ _ ht, Complex.ofReal_sub,
    mul_sum, mul_sub, sum_sub_distrib]

def canonicalGammaSmallNormalizedError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℂ :=
  finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalGammaSmallPrefixError A e N hN L R)

theorem canonicalGammaSmallNormalizedError_eq_combined {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    canonicalGammaSmallNormalizedError A e N hN L R = actualCombinedBVNormalizedError A e N hN L R := by
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  apply finiteAbelTransform_congr_on_Icc _ _ hform
  intro t ht
  exact canonicalGammaSmallPrefixError_eq_combined A e N hN L R t (mem_Icc.mp ht).1

theorem canonicalGammaSmallNormalizedError_pair_budget_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖canonicalGammaSmallNormalizedError A e N hN L R‖ ≤ (1 / 1000000 : ℝ) * reference A N L R := by
  rw [canonicalGammaSmallNormalizedError_eq_combined A e N hN L R hLR]
  exact actualCombinedBVNormalizedError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow

theorem fusedSieveCarrier_small_filter {N : ℝ} (hN : 1 ≤ N) :
    (SieveModel.fusedSieveCarrier N).filter (fun q ↦ q ≤ ⌊N ^ (49 / 100 : ℝ)⌋₊) = Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊ := by
  have hcap : ⌊N ^ (49 / 100 : ℝ)⌋₊ ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [bs, δ]))
  ext q
  simp only [SieveModel.fusedSieveCarrier, mem_filter, mem_Icc]
  omega


theorem canonicalSignedPrimeError_split_combinedBV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) :
    NonSpectral.canonicalSignedPrimeError A e N hN L R t = canonicalGammaSmallPrefixError A e N hN L R t +
      Principal.canonicalRemainingPrimeError A e N hN L R t := by
  unfold NonSpectral.canonicalSignedPrimeError NonSpectral.canonicalWeightedPrefixError
  rw [finite_threshold_split (SieveModel.fusedSieveCarrier N) ⌊N ^ (49 / 100 : ℝ)⌋₊,
    fusedSieveCarrier_small_filter (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le]
  unfold canonicalGammaSmallPrefixError Principal.canonicalRemainingPrimeError NonSpectral.canonicalWeightedPrefixError
  have hg : (∑ q ∈ (SieveModel.fusedSieveCarrier N).filter (fun q => ⌊N ^ (49 / 100 : ℝ)⌋₊ < q),
      SieveModel.actualRhoTwoStageCoefficient A e N hN L R q *
        Dispersion.canonicalRetainedPrefixError A e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t) =
      ∑ q ∈ SieveModel.fusedSieveCarrier N, Dispersion.gammaLargeCoefficient A e N hN L R q *
        Dispersion.canonicalRetainedPrefixError A e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q (A.primeForm (e (.inl 0)) L) t := by
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    simp only [Dispersion.gammaLargeCoefficient, ArithmeticFunction.coe_mk]
    split_ifs <;> simp only [zero_mul]
  rw [hg]
  ring

theorem retainedFullSignedRemainder_split_combinedBV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hLR : L ≤ R) :
    Dispersion.retainedFullSignedRemainder A e N hN L R
      (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      canonicalGammaSmallNormalizedError A e N hN L R +
        finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
          (Principal.canonicalRemainingPrimeError A e N hN L R) +
            canonicalWindowLogMass A (e (.inl 0)) L R * NonSpectral.canonicalSignedMain A e N hN L R := by
  rw [NonSpectral.retainedFullSignedRemainder_eq_canonical_center A e N hN L R hLR]
  have heq : NonSpectral.canonicalSignedPrimeError A e N hN L R =
      canonicalGammaSmallPrefixError A e N hN L R + Principal.canonicalRemainingPrimeError A e N hN L R :=
    funext (canonicalSignedPrimeError_split_combinedBV A e N hN L R)
  rw [heq, map_add]
  rfl

end
end Erdos287.ClassicalDI.NonSpectral.SmallModuli
