import Erdos287.RootDistributionReduction.CoefficientBound
import Erdos287.RootDistributionReduction.Split

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Erdos287.BombieriVinogradov

theorem divisor_index_error_le_weighted_mean (Q : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℝ)
    (hc : ∀ q, |c q| ≤ (q.divisors.card : ℝ) ^ 3) (hdiv : ∀ q ∈ Q, q ∣ m q)
    (X : ℝ) (Z : ℕ) (hZ : ∀ q ∈ Q, m q ∈ Finset.Icc 1 Z) :
    (∑ q ∈ Q, |c q| * progressionDiscrepancy X (m q)) ≤ WeightedBV.divisorWeightedMean 4 X Z := by
  classical
  calc
    _ = ∑ r ∈ Finset.Icc 1 Z, ∑ q ∈ Q.filter (fun q ↦ m q = r), |c q| * progressionDiscrepancy X (m q) :=
      (Finset.sum_fiberwise_of_maps_to hZ _).symm
    _ ≤ ∑ r ∈ Finset.Icc 1 Z, (r.divisors.card : ℝ) ^ 4 * progressionDiscrepancy X r := by
      apply Finset.sum_le_sum
      intro r hr
      have hr0 : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
      letI : NeZero r := ⟨hr0.ne'⟩
      calc
        _ = (∑ q ∈ Q.filter (fun q ↦ m q = r), |c q|) * progressionDiscrepancy X r := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q hq
          rw [(Finset.mem_filter.mp hq).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (divisor_index_fiber_bound Q m c hc hdiv hr0)
          (WeightedBV.progressionDiscrepancy_nonneg X r)
    _ = _ := rfl

attribute [local irreducible] sieveDimension M26

/-- The actual reduced-prime progression error on the sifting-divisor BV range,
for each genuine BFM support pair. -/
def bvProgressionError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (d f : Fin sieveDimension → ℕ) (X : ℝ) : ℝ :=
  ∑ q ∈ bvCarrier A e N hN L R, |actualCoefficient A e N hN L R q| *
    progressionDiscrepancy X
      (primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0)) (addSiftingDivisor d (e (.inl 1)) q) f)

theorem bvProgressionError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {d f : Fin sieveDimension → ℕ}
    (hd : d ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support)
    (hf : f ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support)
    {X : ℝ} (hNX : N ≤ X) :
    bvProgressionError A e N hN L R d f X ≤ X ^ (1 - WeightedBV.bvMargin / 4) := by
  let m := fun q ↦ primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0))
    (addSiftingDivisor d (e (.inl 1)) q) f
  let Z := ⌊X ^ (1 / 2 - WeightedBV.bvMargin)⌋₊
  have hX := hN.trans hNX
  have hX0 := pos_of_M26_quarter_le hX
  have hN1 := one_lt_of_M26_quarter_le hN
  have hdp := (sieve_jointSmallCoefficients_support e _ _ hN1 hd).1
  have hfp := (sieve_jointSmallCoefficients_support e _ _ hN1 hf).1
  have hmod : ∀ q ∈ bvCarrier A e N hN L R, m q ∈ Finset.Icc 1 Z := by
    intro q hq
    have hq0 := actualCarrier_pos A e N hN L R (Finset.mem_filter.mp hq).1
    have hqlevel := (Finset.mem_filter.mp hq).2
    have haug := addSiftingDivisor_pos d (e (.inl 1)) hdp hq0
    have hm0 : 0 < m q := Nat.mul_pos (A.primeSlopes_pos _) (Nat.mul_pos (preSieveModulus_pos _ _)
      (Finset.prod_pos fun i _ ↦ Nat.lcm_pos (haug i) (hfp i)))
    refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
    apply (joint_primeModulus_in_BV_range_M26 A e hD hN hd hf hq0 hqlevel).trans
    exact Real.rpow_le_rpow (pos_of_M26_quarter_le hN).le hNX (by norm_num [WeightedBV.bvMargin])
  have hmean := divisor_index_error_le_weighted_mean (bvCarrier A e N hN L R) m
    (actualCoefficient A e N hN L R) (actualCoefficient_divisor_bound_M26 A e N hN L R)
    (fun q _ ↦ siftingDivisor_dvd_primeModulus A (preSieveCutoff sieveDimension) d f _ _ q) X Z hmod
  apply hmean.trans
  exact WeightedBV.divisorWeightedMean_M26 (by norm_num : (4 : ℕ) ≤ 3000000000000000000) hX le_rfl
    (by norm_num [WeightedBV.bvMargin]) Z (Nat.floor_le (by positivity))

end

end Erdos287.PairPrimeMoment
