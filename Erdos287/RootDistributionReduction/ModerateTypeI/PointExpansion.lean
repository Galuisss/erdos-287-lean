import Erdos287.RootDistributionReduction.ModerateTypeI.CenteredPoint
import Erdos287.RootDistributionReduction.ModerateTypeI.BVSplit

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem hbUnitCenteredRootBox_eq_points {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    hbUnitCenteredRootBox S C q c σ block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            unitRootShortRow S C q c {1} (fun _ ↦ 1) (p.1 * p.2) := by
  classical
  simp only [hbUnitCenteredRootBox, unitRootShortRow, unitShortColumn,
    sum_singleton, one_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro a ha
  rw [typeIResidueTest_product]
  ring

attribute [local irreducible] sieveDimension M26

theorem actualUnitRootHBBox_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (q aux : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitRootHBBox A e N hN f q aux σ block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (p.1 * p.2) := by
  classical
  unfold actualUnitRootHBBox actualUnitLabelShortRow
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact hbUnitCenteredRootBox_eq_points _ _ _ _ _ _ _ _ _ _
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

theorem gammaUnitHBBoxOnPairs_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaUnitHBBoxOnPairs A e N hN f S σ block j box X Y =
      ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            actualUnitPointOnPairs A e N hN f S (p.1 * p.2) := by
  unfold gammaUnitHBBoxOnPairs actualUnitPointOnPairs
  simp_rw [actualUnitRootHBBox_eq_points]
  rw [sum_comm]
  simp only [mul_sum]

end

end Erdos287.PairPrimeMoment
