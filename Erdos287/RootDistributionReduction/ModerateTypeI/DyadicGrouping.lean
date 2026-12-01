import Erdos287.RootDistributionReduction.ModerateTypeI.AdaptiveGrouping
import Erdos287.RootDistributionReduction.ModerateTypeI.Factorization

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26

def gammaDyadicUnitHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock,
    ∑ q ∈ dyadicSlice (gammaTypeICarrier N) mainBlock,
      actualUnitRootHBBox A e N hN f q aux σ block j box X Y

def gammaDyadicUnitPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (auxBlock mainBlock X Y : ℕ) : ℂ :=
  ∑ q ∈ dyadicSlice (gammaTypeICarrier N) mainBlock, squarefreeArithmeticFactor f q *
    ∑ aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock,
      (actualCanonicalUnitRootWindow A e N hN q aux X Y : ℂ)

theorem gammaLargeCoefficient_sum_restrict {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (E : ℕ → ℂ) :
    (∑ q ∈ typeIWFCarrier N, gammaLargeCoefficient A e N hN L R q * E q) =
      ∑ q ∈ gammaTypeICarrier N, gammaLargeCoefficient A e N hN L R q * E q := by
  classical
  symm
  apply sum_subset (gammaTypeICarrier_subset_typeI N)
  intro q hq hnot
  have hz : gammaLargeCoefficient A e N hN L R q = 0 := by
    by_contra hn
    have hs := gammaLargeCoefficient_support A e N hN L R hn
    exact hnot (mem_filter.mpr ⟨mem_inter.mpr ⟨hq, (mem_filter.mp hs.1).1⟩,
      (mem_filter.mp hs.1).2, hs.2⟩)
  rw [hz, zero_mul]

/-- The original main and auxiliary moduli are split before the HB parameter is chosen. -/
theorem canonicalGammaLargeUnitPrimeError_dyadic_labels {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ mainBlock ∈ dyadicSlices (gammaTypeICarrier N),
        ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
          gammaDyadicUnitPrefix A e N hN (gammaLargeCoefficient A e N hN L R)
            auxBlock mainBlock (A.primeForm (e (.inl 0)) L) t := by
  classical
  rw [canonicalGammaLargeUnitPrimeError_eq_fixed_carrier, gammaLargeCoefficient_sum_restrict,
    sum_dyadicSlice_eq (gammaTypeICarrier N)]
  apply sum_congr rfl
  intro mainBlock hmainBlock
  simp_rw [canonicalRetainedUnitPrefixError_full_labels A e N hN, mul_sum]
  rw [sum_comm]
  rw [sum_dyadicSlice_eq (retainedLabelCarrier
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)]
  apply sum_congr rfl
  intro auxBlock hauxBlock
  unfold gammaDyadicUnitPrefix
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [squarefree_gammaLargeCoefficient, mul_sum]

theorem gammaDyadicUnitPrefix_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (auxBlock mainBlock : ℕ) (σ : ℕ → ℝ) (X Y : ℕ) :
    gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock X Y =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
          gammaDyadicUnitHBBox A e N hN f (σ block) auxBlock mainBlock block 1 box X Y) -
        6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
          gammaDyadicUnitHBBox A e N hN f (σ block) auxBlock mainBlock block 2 box X Y) +
        4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
          gammaDyadicUnitHBBox A e N hN f (σ block) auxBlock mainBlock block 3 box X Y) -
        (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
          gammaDyadicUnitHBBox A e N hN f (σ block) auxBlock mainBlock block 4 box X Y)) := by
  classical
  let Q := dyadicSlice (retainedLabelCarrier
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock
  let T := dyadicSlice (gammaTypeICarrier N) mainBlock
  let P := Q ×ˢ T
  let F : ℕ → (ℕ × ℕ) → ℕ → ℂ := fun j p block ↦
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      actualUnitRootHBBox A e N hN f p.2 p.1 (σ block) block j box X Y
  have he : gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock X Y =
      ∑ p ∈ P, (1 : ℂ) * ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * F 1 p block - 6 * F 2 p block + 4 * F 3 p block - F 4 p block) := by
    unfold gammaDyadicUnitPrefix
    simp only [mul_sum, P, sum_product, one_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro aux haux
    apply sum_congr rfl
    intro q hq
    exact actualCanonicalUnitRootWindow_HB_blockwise A e N hN f q aux σ X Y
  rw [he, finite_HB_four_exchange]
  apply sum_congr rfl
  intro block hb
  have hj (j : ℕ) : (∑ p ∈ P, (1 : ℂ) * F j p block) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaDyadicUnitHBBox A e N hN f (σ block) auxBlock mainBlock block j box X Y := by
    rw [show (∑ p ∈ P, (1 : ℂ) * F j p block) =
        ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, ∑ p ∈ P,
          (1 : ℂ) * actualUnitRootHBBox A e N hN f p.2 p.1 (σ block) block j box X Y from
      sum_weighted_sum_exchange P _ (fun _ ↦ 1) _]
    apply sum_congr rfl
    intro box hbox
    simp only [one_mul, P, sum_product, Q, T, gammaDyadicUnitHBBox]
  rw [hj 1, hj 2, hj 3, hj 4]

end

end Erdos287.PairPrimeMoment
