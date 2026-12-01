import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 actualUnitRootHBBox

def gammaDyadicPairCarrier {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  dyadicSlice (gammaTypeICarrier N) mainBlock ×ˢ dyadicSlice
    (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock

def gammaUnitPrefixOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (X Y : ℕ) : ℂ :=
  ∑ p ∈ S, squarefreeArithmeticFactor f p.1 *
    (actualCanonicalUnitRootWindow A e N hN p.1 p.2 X Y : ℂ)

def gammaUnitHBBoxOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ p ∈ S, actualUnitRootHBBox A e N hN f p.1 p.2 σ block j box X Y

theorem gammaDyadicUnitPrefix_eq_pairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (auxBlock mainBlock X Y : ℕ) :
    gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock X Y =
      gammaUnitPrefixOnPairs A e N hN f (gammaDyadicPairCarrier e N hN auxBlock mainBlock) X Y := by
  simp only [gammaDyadicUnitPrefix, gammaUnitPrefixOnPairs, gammaDyadicPairCarrier, sum_product, mul_sum]

theorem gammaDyadicUnitPrefix_split_BV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (d : ℝ)
    (auxBlock mainBlock X Y : ℕ) :
    gammaDyadicUnitPrefix A e N hN f auxBlock mainBlock X Y =
      gammaUnitPrefixOnPairs A e N hN f
        ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∈ gammaBVPairCarrier A e N hN d)) X Y +
      gammaUnitPrefixOnPairs A e N hN f
        ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d)) X Y := by
  classical
  rw [gammaDyadicUnitPrefix_eq_pairs]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- The complementary BV family keeps its literal pair cutoff throughout HB. -/
theorem gammaUnitPrefixOnPairs_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℕ → ℝ) (X Y : ℕ) :
    gammaUnitPrefixOnPairs A e N hN f S X Y =
      ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
          gammaUnitHBBoxOnPairs A e N hN f S (σ block) block 1 box X Y) -
        6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
          gammaUnitHBBoxOnPairs A e N hN f S (σ block) block 2 box X Y) +
        4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
          gammaUnitHBBoxOnPairs A e N hN f S (σ block) block 3 box X Y) -
        (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
          gammaUnitHBBoxOnPairs A e N hN f S (σ block) block 4 box X Y)) := by
  classical
  let F : ℕ → (ℕ × ℕ) → ℕ → ℂ := fun j p block ↦
    ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
      actualUnitRootHBBox A e N hN f p.1 p.2 (σ block) block j box X Y
  have he : gammaUnitPrefixOnPairs A e N hN f S X Y =
      ∑ p ∈ S, (1 : ℂ) * ∑ block ∈ dyadicSlices (Ioc X Y),
        (4 * F 1 p block - 6 * F 2 p block + 4 * F 3 p block - F 4 p block) := by
    unfold gammaUnitPrefixOnPairs
    apply sum_congr rfl
    intro p hp
    simpa only [one_mul, F] using actualCanonicalUnitRootWindow_HB_blockwise A e N hN f p.1 p.2 σ X Y
  rw [he, finite_HB_four_exchange]
  apply sum_congr rfl
  intro block hb
  have hj (j : ℕ) : (∑ p ∈ S, (1 : ℂ) * F j p block) =
      ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaUnitHBBoxOnPairs A e N hN f S (σ block) block j box X Y := by
    simpa only [F, gammaUnitHBBoxOnPairs, one_mul] using
      sum_weighted_sum_exchange S (activeFactorBoxes (Ioc X Y) block j) (fun _ ↦ (1 : ℂ))
        (fun p box ↦ actualUnitRootHBBox A e N hN f p.1 p.2 (σ block) block j box X Y)
  rw [hj 1, hj 2, hj 3, hj 4]

end

end Erdos287.PairPrimeMoment
