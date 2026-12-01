import Erdos287.ClassicalDI.Dispersion.FusedMoment
import Erdos287.ClassicalDI.Dispersion.Canonical
import Erdos287.RootDistributionReduction.RetainedHB

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ}

theorem retainedRootTest_normalizedMangoldt_eq_Abel (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) (hLR : L ≤ R) :
    (retainedRootTest A e N hN L R (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      ∑ d ∈ (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
      ∑ f ∈ (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) d : ℂ) *
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f : ℂ) *
        divisorRootAbel A preCutoff (e (.inl 0)) (e (.inl 1)) L R q (extendDivisor e d) (extendDivisor e f) := by
  rw [retainedRootTest_eq_divisorPairs, Complex.ofReal_sum]
  apply sum_congr rfl
  intro d hd
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro f hf
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  apply congrArg (fun z : ℂ =>
    (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) d : ℂ) *
    (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f : ℂ) * z)
  exact divisorRootTest_normalizedMangoldt_Abel A preCutoff (e (.inl 0)) (e (.inl 1)) L R q
    (extendDivisor e d) (extendDivisor e f) hLR

theorem retainedRootTest_eq_prefix_transform (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) (hLR : L ≤ R) :
    (retainedRootTest A e N hN L R (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L q) := by
  rw [retainedRootTest_normalizedMangoldt_eq_Abel A e N hN L R q hLR]
  have he : retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L q =
      fun t => ∑ p ∈ (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support ×ˢ
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        ((SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.1 : ℂ) *
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.2 : ℂ)) *
        divisorRootPrimePrefix A preCutoff (e (.inl 0)) (e (.inl 1)) L q (extendDivisor e p.1) (extendDivisor e p.2) t := by
    funext t
    rw [sum_product]
    rfl
  rw [he, finiteAbelTransform_weighted_sum]
  simp only [sum_product, ← divisorRootAbel_eq_transform]

def retainedSignedPrimePrefix (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) : ℂ :=
  (∑ q ∈ SieveModel.fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
    retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L q t) -
    (actualMain A e N hN L R : ℂ) * ∑ q ∈ SieveModel.rhoSieveCarrier N, actualRhoCoefficient A N q *
      retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L q t

theorem retainedFullSignedRemainder_eq_prefix_transform (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hLR : L ≤ R) :
    retainedFullSignedRemainder A e N hN L R (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (retainedSignedPrimePrefix A e N hN L R) := by
  unfold retainedFullSignedRemainder
  simp_rw [retainedRootTest_eq_prefix_transform A e N hN L R _ hLR]
  symm
  exact finiteAbelTransform_finite_model _ _ (SieveModel.fusedSieveCarrier N) (SieveModel.rhoSieveCarrier N)
    (actualRhoTwoStageCoefficient A e N hN L R) (actualRhoCoefficient A N)
    (actualMain A e N hN L R : ℂ)
    (retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L)
    (retainedDivisorPrimePrefix A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L)

end
end Erdos287.ClassicalDI.Dispersion
