import Erdos287.RootDistributionReduction.RetainedAnalysis
import Erdos287.RootDistributionReduction.HBSeparatedRoot

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

theorem finiteAbelTransform_weighted_sum {ι : Type*} (X Y : ℕ) (S : Finset ι) (c : ι → ℂ) (F : ι → ℕ → ℂ) :
    finiteAbelTransform X Y (fun t ↦ ∑ i ∈ S, c i * F i t) =
      ∑ i ∈ S, c i * finiteAbelTransform X Y (F i) := by
  have he : (fun t ↦ ∑ i ∈ S, c i * F i t) = ∑ i ∈ S, c i • F i := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  rfl

theorem finiteAbelTransform_finite_model {ι κ : Type*} (X Y : ℕ)
    (S : Finset ι) (T : Finset κ) (c : ι → ℂ) (d : κ → ℂ) (a : ℂ) (F : ι → ℕ → ℂ) (G : κ → ℕ → ℂ) :
    finiteAbelTransform X Y (fun t ↦ (∑ i ∈ S, c i * F i t) - a * ∑ j ∈ T, d j * G j t) =
      (∑ i ∈ S, c i * finiteAbelTransform X Y (F i)) - a * ∑ j ∈ T, d j * finiteAbelTransform X Y (G j) := by
  have he : (fun t ↦ (∑ i ∈ S, c i * F i t) - a * ∑ j ∈ T, d j * G j t) =
      (fun t ↦ ∑ i ∈ S, c i * F i t) - a • (fun t ↦ ∑ j ∈ T, d j * G j t) := rfl
  rw [he, map_sub, map_smul, finiteAbelTransform_weighted_sum, finiteAbelTransform_weighted_sum]
  rfl

attribute [local irreducible] sieveDimension M26

theorem retainedRootTest_eq_divisorRootTests {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) (q : ℕ) :
    retainedRootTest A e N hN L R g q =
      ∑ d ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        ∑ f ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) d *
            sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) f *
            divisorRootTest A (preSieveCutoff sieveDimension) (e (.inl 1)) (Finset.Ioc L R) q (extendDivisor e d) (extendDivisor e f) g :=
  retainedRootTest_eq_divisorPairs A e N hN L R g q

theorem retainedRootTest_normalizedMangoldt_eq_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) (hLR : L ≤ R) :
    (retainedRootTest A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      ∑ d ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        ∑ f ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) d : ℂ) *
            (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) f : ℂ) *
            divisorRootAbel A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L R q (extendDivisor e d) (extendDivisor e f) := by
  rw [retainedRootTest_eq_divisorRootTests, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [complex_finset_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Complex.ofReal_mul, Complex.ofReal_mul, divisorRootTest_normalizedMangoldt_Abel _ _ _ _ _ _ _ _ _ hLR]

def retainedDivisorPrimePrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L q t : ℕ) : ℂ :=
  ∑ p ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support ×ˢ
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    ((sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) p.1 : ℂ) *
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) p.2 : ℂ)) *
      divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L q (extendDivisor e p.1) (extendDivisor e p.2) t

theorem retainedRootTest_eq_prefix_transform {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) (hLR : L ≤ R) :
    (retainedRootTest A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (retainedDivisorPrimePrefix A e N hN L q) := by
  rw [retainedRootTest_normalizedMangoldt_eq_Abel A e N hN L R q hLR]
  have he : retainedDivisorPrimePrefix A e N hN L q =
      fun t ↦ ∑ p ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support ×ˢ
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        ((sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) p.1 : ℂ) *
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN) p.2 : ℂ)) *
          divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L q (extendDivisor e p.1) (extendDivisor e p.2) t := rfl
  rw [he, finiteAbelTransform_weighted_sum]
  simp only [Finset.sum_product, ← divisorRootAbel_eq_transform]

def retainedSignedPrimePrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  (∑ q ∈ fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R q *
    retainedDivisorPrimePrefix A e N hN L q t) - (actualTwoStageMain A e N hN L R : ℂ) *
      ∑ q ∈ rhoSieveCarrier N, actualRhoCoefficient A N q * retainedDivisorPrimePrefix A e N hN L q t

/-- The original full signed normalized-Λ error is the Abel transform of one
actual retained-tuple prefix, whose every CRT class has the separated HB expansion. -/
theorem retainedFullSignedRemainder_eq_prefix_transform {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (retainedSignedPrimePrefix A e N hN L R) := by
  unfold retainedFullSignedRemainder
  simp_rw [retainedRootTest_eq_prefix_transform A e N hN L R _ hLR]
  symm
  exact finiteAbelTransform_finite_model _ _ (fusedSieveCarrier N) (rhoSieveCarrier N)
    (actualRhoTwoStageCoefficient A e N hN L R) (actualRhoCoefficient A N)
    (actualTwoStageMain A e N hN L R : ℂ) (retainedDivisorPrimePrefix A e N hN L) (retainedDivisorPrimePrefix A e N hN L)

end

end Erdos287.PairPrimeMoment
