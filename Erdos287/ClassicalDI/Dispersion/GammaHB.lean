import Erdos287.ClassicalDI.Dispersion.UnitHB
import Erdos287.ClassicalDI.Dispersion.GammaProperties
import Erdos287.ClassicalDI.Dispersion.AdaptiveHB

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def gammaHBExpansion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) (σ₀ : ℕ → ℕ → ℕ → ℝ) : ℂ :=
  ∑ q ∈ SieveModel.fusedSieveCarrier N,
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
  ∑ block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
    (4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 1,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        (gammaLargeCoefficient A e N hN L R) q aux (σ₀ aux q block) block 1 box (A.primeForm (e (.inl 0)) L) t) -
     6 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 2,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        (gammaLargeCoefficient A e N hN L R) q aux (σ₀ aux q block) block 2 box (A.primeForm (e (.inl 0)) L) t) +
     4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 3,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        (gammaLargeCoefficient A e N hN L R) q aux (σ₀ aux q block) block 3 box (A.primeForm (e (.inl 0)) L) t) -
      (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 4,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        (gammaLargeCoefficient A e N hN L R) q aux (σ₀ aux q block) block 4 box (A.primeForm (e (.inl 0)) L) t))

theorem canonicalGammaLargeUnitPrimeError_eq_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) (σ₀ : ℕ → ℕ → ℕ → ℝ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t = gammaHBExpansion A e N hN L R t σ₀ := by
  unfold canonicalGammaLargeUnitPrimeError canonicalRetainedUnitPrefixError gammaHBExpansion
  conv_lhs => simp only [mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro aux haux
  conv_lhs => rw [← squarefree_gammaLargeCoefficient A e N hN L R]
  exact actualCanonicalUnitRootWindow_adaptiveHB A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
    (gammaLargeCoefficient A e N hN L R) q aux (σ₀ aux q) (A.primeForm (e (.inl 0)) L) t

end
end Erdos287.ClassicalDI.Dispersion
