import Erdos287.RootDistributionReduction.VeryLongPayment.RootExpansion

/-! The original large-Gamma unit prefix equals its literal complete HB family of boxes. -/

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem canonicalRetainedUnitPrefixError_full_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q X Y : ℕ) :
    canonicalRetainedUnitPrefixError A e N hN q X Y =
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        (actualCanonicalUnitRootWindow A e N hN q aux X Y : ℂ) := by
  classical
  unfold canonicalRetainedUnitPrefixError combinedBVAuxiliaryLabels
  apply sum_subset (filter_subset _ _)
  intro aux haux hnot
  have hbad : ¬actualPoissonLabelGood A e N 1 aux q := by
    intro hg
    exact hnot (mem_filter.mpr ⟨haux, hg.1, hg.2.1⟩)
  simp only [actualCanonicalUnitRootWindow, dif_neg hbad, Complex.ofReal_zero]

theorem weightedCanonicalUnitPrefix_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (σ : ℝ) (X Y : ℕ) :
    (∑ q ∈ typeIWFCarrier N, squarefreeArithmeticFactor f q * canonicalRetainedUnitPrefixError A e N hN q X Y) =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1, actualUnitHBBox A e N hN f σ block 1 box X Y) -
          6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2, actualUnitHBBox A e N hN f σ block 2 box X Y) +
          4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3, actualUnitHBBox A e N hN f σ block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4, actualUnitHBBox A e N hN f σ block 4 box X Y)) := by
  classical
  let Q := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  let P := Q ×ˢ typeIWFCarrier N
  let F : ℕ → (ℕ × ℕ) → ℕ → ℂ := fun j p block =>
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, actualUnitRootHBBox A e N hN f p.2 p.1 σ block j box X Y
  have he : (∑ q ∈ typeIWFCarrier N, squarefreeArithmeticFactor f q * canonicalRetainedUnitPrefixError A e N hN q X Y) =
      ∑ p ∈ P, (1 : ℂ) * ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * F 1 p block - 6 * F 2 p block + 4 * F 3 p block - F 4 p block) := by
    simp_rw [canonicalRetainedUnitPrefixError_full_labels A e N hN, mul_sum]
    rw [sum_comm, sum_product]
    apply sum_congr rfl
    intro aux haux
    apply sum_congr rfl
    intro q hq
    simpa only [one_mul, F] using actualCanonicalUnitRootWindow_HB A e N hN f q aux σ X Y
  rw [he, finite_HB_four_exchange]
  apply sum_congr rfl
  intro block hblock
  have hj (j : ℕ) : (∑ p ∈ P, (1 : ℂ) * F j p block) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, actualUnitHBBox A e N hN f σ block j box X Y := by
    rw [show (∑ p ∈ P, (1 : ℂ) * F j p block) =
        ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, ∑ p ∈ P,
          (1 : ℂ) * actualUnitRootHBBox A e N hN f p.2 p.1 σ block j box X Y from
      sum_weighted_sum_exchange P _ (fun _ => 1) _]
    apply sum_congr rfl
    intro box hbox
    simp only [one_mul, P, sum_product, Q, actualUnitHBBox]
  rw [hj 1, hj 2, hj 3, hj 4]

theorem canonicalGammaLargeUnitPrimeError_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (σ : ℝ) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 1,
          actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block 1 box (A.primeForm (e (.inl 0)) L) t) -
         6 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 2,
          actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block 2 box (A.primeForm (e (.inl 0)) L) t) +
         4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 3,
          actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block 3 box (A.primeForm (e (.inl 0)) L) t) -
         (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 4,
          actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block 4 box (A.primeForm (e (.inl 0)) L) t)) := by
  have he := weightedCanonicalUnitPrefix_HB A e N hN (gammaLargeCoefficient A e N hN L R) σ
    (A.primeForm (e (.inl 0)) L) t
  rw [squarefree_gammaLargeCoefficient] at he
  rw [canonicalGammaLargeUnitPrimeError_eq_fixed_carrier]
  exact he

end
end Erdos287.PairPrimeMoment
