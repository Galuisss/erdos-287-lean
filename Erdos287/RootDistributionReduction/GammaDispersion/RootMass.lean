import Erdos287.RootDistributionReduction.PrefixZeroMode.UnsplitGammaZero
import Erdos287.RootDistributionReduction.ModerateTypeI.DensityBudget
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)

abbrev GammaDensityRoot := ActualDensityRoot A e N
  (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
  (fusedSieveCarrier N) 1

def actualGammaRootTotientSquareMass (L R : ℕ) (P : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i : GammaDensityRoot A e hN,
    ‖actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L R) i‖ *
      ((actualDensityModulus i).divisors.card : ℝ) ^ (2 : ℕ) / (actualDensityModulus i).totient

theorem gammaDensityWeight_totient_sum (f : ArithmeticFunction ℂ) :
    (∑ i : GammaDensityRoot A e hN, ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) =
      ∑ q ∈ fusedSieveCarrier N, ∑ aux ∈ retainedLabelCarrier
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          actualRootDensityMass A e N hN f q aux := by
  rw [Fintype.sum_sigma]
  have he (d : ActualDensityLabel A e N
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
      (fusedSieveCarrier N) 1) :
      (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
        ‖actualDensityWeight hN f ⟨d, a⟩‖ / (actualDensityModulus ⟨d, a⟩).totient) =
        actualRootDensityMass A e N hN f d.val.2 d.val.1 := by
    have hd := actualDensityLabel_good d
    unfold actualRootDensityMass
    rw [dite_eq_left hd]
    simp only [actualDensityWeight, actualDensityModulus, mul_one]
    rw [← sum_div]
    congr 1
    exact (finset_sum_eq_subtype_sum (retainedAuxiliaryRoots A e d.val.1) (fun a : ℕ ↦
      ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f d.val.1 d.val.2 hd.2.1 a‖)).symm
  simp_rw [he]
  rw [← finset_sum_eq_subtype_sum (actualDensityLabels A e N
    (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (fusedSieveCarrier N) 1) (fun p : ℕ × ℕ ↦ actualRootDensityMass A e N hN f p.2 p.1)]
  unfold actualDensityLabels
  rw [sum_filter]
  have hbad (p : ℕ × ℕ) :
      (if actualPoissonLabelGood A e N 1 p.1 p.2 then actualRootDensityMass A e N hN f p.2 p.1 else 0) =
        actualRootDensityMass A e N hN f p.2 p.1 := by
    split_ifs with hp
    · rfl
    · simp only [actualRootDensityMass, dite_eq_right hp]
  simp_rw [hbad]
  rw [sum_product, sum_comm]

theorem actualGammaRootTotientSquareMass_M26
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (L R : ℕ) (P : Finset (ℕ × ℕ)) :
    actualGammaRootTotientSquareMass A e hN L R P ≤ N ^ (4 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hT : fusedSieveCarrier N ⊆ typeIWFCarrier N := by
    intro q hq
    have hh := fusedSieveCarrier_bounds hN1 hq
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor hh.2⟩
  have hτ (i : GammaDensityRoot A e hN) :
      ((actualDensityModulus i).divisors.card : ℝ) ^ (2 : ℕ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hg := actualDensityLabel_good i.1
    have hq : i.1.val.2 ∈ fusedSieveCarrier N := (mem_product.mp (mem_filter.mp i.1.property).1).2
    have hbound := canonical_prime_modulus_le_small_power_M26 A e hD hN hg.2.2.1
      (fusedSieveCarrier_bounds hN1 hq).2
    have hcube : (actualDensityModulus i : ℝ) ≤ N ^ (3 : ℕ) := by
      apply (show (actualDensityModulus i : ℝ) ≤ N ^ (11 / 20 : ℝ) from by
        simpa only [actualDensityModulus, mul_one] using hbound).trans
      rw [← Real.rpow_natCast N 3]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact divisor_pow_le_tiny_rpow_M26 hN (NeZero.pos _) hcube
      ((by norm_num : 2 ≤ 26).trans sieveDimension_ge_26)
  have hmass : (∑ i : GammaDensityRoot A e hN,
      ‖actualDensityWeight hN (gammaLargeCoefficient A e N hN L R) i‖ /
        (actualDensityModulus i).totient) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
    rw [gammaDensityWeight_totient_sum]
    apply (sum_le_sum_of_subset_of_nonneg hT
      (fun q hq _ ↦ sum_nonneg fun aux ha ↦ actualRootDensityMass_nonneg A e N hN _ q aux)).trans
    exact actualRootDensityMass_sum_M26 A e hN _ (gammaLargeCoefficient_divisor_six_bound A e N hN L R)
      (by norm_num : 6 + 1 ≤ 3000000000000000000)
  calc
    _ ≤ ∑ i : GammaDensityRoot A e hN, N ^ (1 / (10 : ℝ) ^ 18) *
        (‖actualDensityWeight hN (gammaLargeCoefficient A e N hN L R) i‖ / (actualDensityModulus i).totient) := by
      apply sum_le_sum
      intro i hi
      have hw : ‖actualPairCarrierRootWeight P hN (gammaLargeCoefficient A e N hN L R) i‖ ≤
          ‖actualDensityWeight hN (gammaLargeCoefficient A e N hN L R) i‖ := by
        unfold actualPairCarrierRootWeight
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
      have hh := div_le_div_of_nonneg_right (mul_le_mul hw (hτ i) (by positivity) (norm_nonneg _))
        (Nat.cast_nonneg (actualDensityModulus i).totient)
      exact hh.trans_eq (by ring)
    _ = N ^ (1 / (10 : ℝ) ^ 18) * ∑ i : GammaDensityRoot A e hN,
        ‖actualDensityWeight hN (gammaLargeCoefficient A e N hN L R) i‖ /
          (actualDensityModulus i).totient := (mul_sum _ _ _).symm
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
