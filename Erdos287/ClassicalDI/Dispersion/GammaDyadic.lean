import Erdos287.ClassicalDI.Dispersion.GammaHB
import Erdos287.ClassicalDI.Dispersion.LabelSupport
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def largeGammaCarrier (N : ℝ) : Finset ℕ :=
  (SieveModel.fusedSieveCarrier N).filter (fun q => ⌊N ^ (49 / 100 : ℝ)⌋₊ < q)

def gammaDyadicUnitHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock,
  ∑ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock,
    actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f q aux σ₀ block j box X Y

def gammaDyadicUnitPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (auxBlock mainBlock X Y : ℕ) : ℂ :=
  ∑ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, squarefreeArithmeticFactor f q *
  ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock,
    (actualCanonicalUnitRootWindow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y : ℂ)

theorem gammaLargeCoefficient_sum_restrict {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (E : ℕ → ℂ) :
    (∑ q ∈ SieveModel.fusedSieveCarrier N, gammaLargeCoefficient A e N hN L R q * E q) =
      ∑ q ∈ largeGammaCarrier N, gammaLargeCoefficient A e N hN L R q * E q := by
  classical
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hnot
  have hz : gammaLargeCoefficient A e N hN L R q = 0 := by
    by_contra hn
    have hs := gammaLargeCoefficient_support A e N hN L R hn
    exact hnot (mem_filter.mpr ⟨hs.1, hs.2.1⟩)
  rw [hz, zero_mul]

theorem canonicalGammaLargeUnitPrimeError_dyadic_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
        gammaDyadicUnitPrefix A e N hN (gammaLargeCoefficient A e N hN L R)
          auxBlock mainBlock (A.primeForm (e (.inl 0)) L) t := by
  classical
  rw [canonicalGammaLargeUnitPrimeError, gammaLargeCoefficient_sum_restrict,
    sum_dyadicSlice_eq (largeGammaCarrier N)]
  apply sum_congr rfl
  intro mainBlock hmainBlock
  unfold canonicalRetainedUnitPrefixError
  simp_rw [mul_sum]
  rw [sum_comm, sum_dyadicSlice_eq (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)]
  apply sum_congr rfl
  intro auxBlock hauxBlock
  unfold gammaDyadicUnitPrefix
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [squarefree_gammaLargeCoefficient, mul_sum]

theorem gammaDyadicUnitPrefix_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (auxBlock mainBlock : ℕ) (σ₀ : ℕ → ℝ) (X Y : ℕ) :
    gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock X Y =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
          gammaDyadicUnitHBBox A e N hN f (σ₀ block) auxBlock mainBlock block 1 box X Y) -
         6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
          gammaDyadicUnitHBBox A e N hN f (σ₀ block) auxBlock mainBlock block 2 box X Y) +
         4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
          gammaDyadicUnitHBBox A e N hN f (σ₀ block) auxBlock mainBlock block 3 box X Y) -
          (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
          gammaDyadicUnitHBBox A e N hN f (σ₀ block) auxBlock mainBlock block 4 box X Y)) := by
  classical
  let Q := dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock
  let T := dyadicSlice (largeGammaCarrier N) mainBlock
  let P := Q ×ˢ T
  let F : ℕ → (ℕ × ℕ) → ℕ → ℂ := fun j p block =>
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f p.2 p.1 (σ₀ block) block j box X Y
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
    exact actualCanonicalUnitRootWindow_adaptiveHB A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f q aux σ₀ X Y
  rw [he, finite_HB_four_exchange]
  apply sum_congr rfl
  intro block hb
  have hj (j : ℕ) : (∑ p ∈ P, (1 : ℂ) * F j p block) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaDyadicUnitHBBox A e N hN f (σ₀ block) auxBlock mainBlock block j box X Y := by
    rw [show (∑ p ∈ P, (1 : ℂ) * F j p block) =
        ∑ box ∈ activeFactorBoxes (Ioc X Y) block j, ∑ p ∈ P,
          (1 : ℂ) * actualUnitRootHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
            f p.2 p.1 (σ₀ block) block j box X Y from sum_weighted_sum_exchange P _ (fun _ => 1) _]
    apply sum_congr rfl
    intro box hbox
    simp only [one_mul, P, sum_product, Q, T, gammaDyadicUnitHBBox]
  rw [hj 1, hj 2, hj 3, hj 4]

end
end Erdos287.ClassicalDI.Dispersion
