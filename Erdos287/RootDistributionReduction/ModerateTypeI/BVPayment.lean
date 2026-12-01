import Erdos287.RootDistributionReduction.ModerateTypeI.BVSplit
import Erdos287.RootDistributionReduction.ModerateTypeI.BVUnitWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def gammaPairFamilyUnitPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) (S : Finset (ℕ × ℕ)) (X Y : ℕ) : ℂ :=
  ∑ p ∈ S, (actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1 *
    (actualCanonicalUnitRootWindow A e N hN p.1 p.2 X Y : ℂ)

theorem gammaPairFamilyUnitPrefix_BV_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) {d : ℝ} (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ gammaBVPairCarrier A e N hN d)
    (X Y : ℕ) (hNX : N ≤ X) (hXY : X ≤ Y) :
    ‖gammaPairFamilyUnitPrefix A e N hN L R t S X Y‖ ≤ 4 * (Y : ℝ) ^ (1 - d / 8) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hNY : N ≤ (Y : ℝ) := hNX.trans (by exact_mod_cast hXY)
  have he : ‖gammaPairFamilyUnitPrefix A e N hN L R t S X Y‖ ≤
      2 * (gammaPairBVProgressionError A e N hN L R t S X +
        gammaPairBVProgressionError A e N hN L R t S Y) := by
    unfold gammaPairFamilyUnitPrefix
    calc
      _ ≤ ∑ p ∈ S, ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ *
          (actualAuxiliaryRootMass A e N hN p.2 *
            (2 * (Erdos287.BombieriVinogradov.progressionDiscrepancy X (combinedBVModulus A e p) +
              Erdos287.BombieriVinogradov.progressionDiscrepancy Y (combinedBVModulus A e p)))) := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro p hp
        have hh := gammaBVPairCarrier_data A e N hN d (hS hp)
        have hq := (gammaTypeICarrier_bounds hN0 hh.1).1
        have haux := Nat.pos_of_ne_zero (combinedBV_auxiliary_data A e N hN hh.2.1).1.ne_zero
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (actualCanonicalUnitRootWindow_BV_bound A e N hN p.1 p.2 X Y hq haux hXY) (norm_nonneg _)
      _ = _ := by
        unfold gammaPairBVProgressionError
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
  have hX := gammaPairBVProgressionError_M26 A e hN L R t hd hd' S hS hNX
  have hY := gammaPairBVProgressionError_M26 A e hN L R t hd hd' S hS hNY
  have hpower : (X : ℝ) ^ (1 - d / 8) ≤ (Y : ℝ) ^ (1 - d / 8) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXY) (by linarith only [hd'])
  exact he.trans (by linarith only [hX, hY, hpower])

theorem gammaUnitPrefixOnPairs_eq_family {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ∈ gammaTypeICarrier N) (X Y : ℕ) :
    gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S X Y =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        gammaPairFamilyUnitPrefix A e N hN L R t S X Y := by
  classical
  unfold gammaUnitPrefixOnPairs
  rw [squarefree_gammaLargeCoefficient]
  have hpoint (p : ℕ × ℕ) (hp : p ∈ S) : gammaLargeCoefficient A e N hN L R p.1 =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        (actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1 := by
    rw [gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp (hS p hp)).2.1]
    have he := congrArg (fun f : ArithmeticFunction ℂ ↦ f p.1)
      (actualRhoTwoStageCoefficient_family_M26 A e N hN L R)
    simpa only [FactorableUpper.arithmetic_sum_apply, ArithmeticFunction.smul_map, smul_eq_mul] using he
  calc
    _ = ∑ p ∈ S, ∑ t : RosserFourierIndex N,
        rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
          ((actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1 *
            (actualCanonicalUnitRootWindow A e N hN p.1 p.2 X Y : ℂ)) := by
      apply sum_congr rfl
      intro p hp
      rw [hpoint p hp, sum_mul]
      apply sum_congr rfl
      intro t ht
      ring
    _ = _ := by rw [sum_comm]; simp only [gammaPairFamilyUnitPrefix, mul_sum]

theorem gammaUnitPrefixOnPairs_BV_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    {d : ℝ} (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ gammaBVPairCarrier A e N hN d)
    (X Y : ℕ) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S X Y‖ ≤
      N ^ (1 - d / 16) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hd0 : 0 < d := (by norm_num [WeightedBV.bvMargin] : (0 : ℝ) < WeightedBV.bvMargin).trans_le hd
  have hlevel := largeRosserLevel_bounds_M26 hN
  have hcoef := gammaTypeI_family_l1_budget_M26 hN hlevel.1 hlevel.2
  have h4 : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  rw [gammaUnitPrefixOnPairs_eq_family A e N hN L R S
    (fun p hp ↦ (gammaBVPairCarrier_data A e N hN d (hS hp)).1)]
  calc
    _ ≤ ∑ t : RosserFourierIndex N,
        ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖ * (4 * (Y : ℝ) ^ (1 - d / 8)) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (gammaPairFamilyUnitPrefix_BV_bound A e hN L R t hd hd' S hS X Y hNX hXY)
        (norm_nonneg _)
    _ = (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖) *
        (4 * (Y : ℝ) ^ (1 - d / 8)) := (sum_mul _ _ _).symm
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        (N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 + 1 / (10 : ℝ) ^ 18)) ^ (1 - d / 8)) := by
      apply mul_le_mul hcoef _ (by positivity) (by positivity)
      exact mul_le_mul h4 (Real.rpow_le_rpow (by positivity) hYN (by linarith only [hd'])) (by positivity) (by positivity)
    _ = N ^ (2 / (10 : ℝ) ^ 18 + (1 + 1 / (10 : ℝ) ^ 18) * (1 - d / 8)) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by
      dsimp [WeightedBV.bvMargin] at hd
      nlinarith only [hd, hd0])

end

end Erdos287.PairPrimeMoment
