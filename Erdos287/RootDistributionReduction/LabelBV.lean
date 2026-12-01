import Erdos287.RootDistributionReduction.LabelBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

theorem addSiftingDivisor_coordinate_dvd {k : ℕ} (d : Fin k → ℕ) (j : Fin k) (q : ℕ) (i : Fin k) :
    d i ∣ addSiftingDivisor d j q i := by
  by_cases hij : i = j
  · subst i; simpa only [addSiftingDivisor, Function.update_self] using Nat.dvd_lcm_left (d j) q
  · simp only [addSiftingDivisor, Function.update_of_ne hij, dvd_refl]

theorem original_coordinate_dvd_primeModulus {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (d f : Fin k → ℕ) (i j a : Fin k) (q : ℕ) :
    d a ∣ primeModulus A U i (addSiftingDivisor d j q) f ∧
      f a ∣ primeModulus A U i (addSiftingDivisor d j q) f := by
  have hprod := Finset.dvd_prod_of_mem (fun b ↦ Nat.lcm (addSiftingDivisor d j q b) (f b)) (Finset.mem_univ a)
  constructor
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (((addSiftingDivisor_coordinate_dvd d j q a).trans (Nat.dvd_lcm_left _ _)).trans hprod) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((Nat.dvd_lcm_right _ _).trans hprod) _) _

attribute [local irreducible] sieveDimension M26

def bvLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    Finset (DivisorLabel sieveDimension) :=
  ((sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support ×ˢ
    (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support) ×ˢ bvCarrier A e N hN L R

def labelModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x : DivisorLabel sieveDimension) : ℕ :=
  primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0)) (addSiftingDivisor x.1.1 (e (.inl 1)) x.2) x.1.2

def labelCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (x : DivisorLabel sieveDimension) : ℝ :=
  sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) x.1.1 *
    sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) x.1.2 * actualCoefficient A e N hN L R x.2

theorem labelCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (x : DivisorLabel sieveDimension) : |labelCoefficient A e N hN L R x| ≤ (x.2.divisors.card : ℝ) ^ 3 := by
  have hd := abs_sieve_jointSmallCoefficients_le_one e (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)
    (rhoPrimeCutoff N) N (one_lt_of_M26_quarter_le hN) x.1.1
  have hf := abs_sieve_jointSmallCoefficients_le_one e (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)
    (rhoPrimeCutoff N) N (one_lt_of_M26_quarter_le hN) x.1.2
  have hc := actualCoefficient_divisor_bound_M26 A e N hN L R x.2
  rw [labelCoefficient, abs_mul, abs_mul]
  have ht := mul_le_mul (mul_le_mul hd hf (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
  simpa only [one_mul, sieveJointSmallCoefficients] using ht

theorem labelModulus_divisors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x : DivisorLabel sieveDimension) :
    (∀ i, x.1.1 i ∣ labelModulus A e x) ∧ (∀ i, x.1.2 i ∣ labelModulus A e x) ∧ x.2 ∣ labelModulus A e x :=
  ⟨fun i ↦ (original_coordinate_dvd_primeModulus A _ x.1.1 x.1.2 _ _ i x.2).1,
    fun i ↦ (original_coordinate_dvd_primeModulus A _ x.1.1 x.1.2 _ _ i x.2).2,
    siftingDivisor_dvd_primeModulus A _ x.1.1 x.1.2 _ _ x.2⟩

theorem labelModulus_pos {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {x : DivisorLabel sieveDimension} (hx : x ∈ bvLabels A e N hN L R) : 0 < labelModulus A e x := by
  obtain ⟨hdf, hq⟩ := Finset.mem_product.mp hx
  obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
  have hdp := (sieve_jointSmallCoefficients_support e _ _ (one_lt_of_M26_quarter_le hN) hd).1
  have hfp := (sieve_jointSmallCoefficients_support e _ _ (one_lt_of_M26_quarter_le hN) hf).1
  have hq0 := actualCarrier_pos A e N hN L R (Finset.mem_filter.mp hq).1
  have haug := addSiftingDivisor_pos x.1.1 (e (.inl 1)) hdp hq0
  exact Nat.mul_pos (A.primeSlopes_pos _) (Nat.mul_pos (preSieveModulus_pos _ _)
    (Finset.prod_pos fun i _ ↦ Nat.lcm_pos (haug i) (hfp i)))

def fullBVProgressionError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (X : ℝ) : ℝ :=
  ∑ x ∈ bvLabels A e N hN L R, |labelCoefficient A e N hN L R x| * progressionDiscrepancy X (labelModulus A e x)

/-- Weighted BV pays the full actual divisor-pair and sifting-divisor root family
on its sub-square-root modulus range. -/
theorem fullBVProgressionError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {X : ℝ} (hNX : N ≤ X) :
    fullBVProgressionError A e N hN L R X ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  classical
  let T := bvLabels A e N hN L R
  let m := labelModulus A e
  let c := labelCoefficient A e N hN L R
  let Z := ⌊X ^ (1 / 2 - WeightedBV.bvMargin)⌋₊
  let C := X ^ (1 / (10 : ℝ) ^ 18)
  have hX := hN.trans hNX
  have hX0 := pos_of_M26_quarter_le hX
  have hX1 := (one_lt_of_M26_quarter_le hX).le
  have hmap : ∀ x ∈ T, m x ∈ Finset.Icc 1 Z := by
    intro x hx
    obtain ⟨hdf, hq⟩ := Finset.mem_product.mp hx
    obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
    have hq0 := actualCarrier_pos A e N hN L R (Finset.mem_filter.mp hq).1
    have hm0 := labelModulus_pos A e N hN L R hx
    refine Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩
    apply (joint_primeModulus_in_BV_range_M26 A e hD hN hd hf hq0 (Finset.mem_filter.mp hq).2).trans
    exact Real.rpow_le_rpow (pos_of_M26_quarter_le hN).le hNX (by norm_num [WeightedBV.bvMargin])
  have hcollision : ∀ r ∈ Finset.Icc 1 Z, (∑ x ∈ T.filter (fun x ↦ m x = r), |c x|) ≤ C := by
    intro r hr
    have hr0 : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hrX : (r : ℝ) ≤ X ^ 3 := by
      have hfloor : (Z : ℝ) ≤ X ^ (1 / 2 - WeightedBV.bvMargin) := Nat.floor_le (by positivity)
      have hexp : X ^ (1 / 2 - WeightedBV.bvMargin) ≤ X ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [WeightedBV.bvMargin])
      calc
        (r : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        _ ≤ X ^ (1 / 2 - WeightedBV.bvMargin) := hfloor
        _ ≤ X ^ (3 : ℝ) := hexp
        _ = X ^ (3 : ℕ) := Real.rpow_natCast X 3
    exact divisor_label_fiber_tiny_M26 T m c (fun x _ ↦ labelModulus_divisors A e x)
      (fun x _ ↦ labelCoefficient_divisor_bound A e N hN L R x) hX hr0 hrX
  have hmean : fullBVProgressionError A e N hN L R X ≤ C * WeightedBV.divisorWeightedMean 0 X Z := by
    calc
      _ = ∑ r ∈ Finset.Icc 1 Z, ∑ x ∈ T.filter (fun x ↦ m x = r), |c x| * progressionDiscrepancy X (m x) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ r ∈ Finset.Icc 1 Z, C * progressionDiscrepancy X r := by
        apply Finset.sum_le_sum
        intro r hr
        letI : NeZero r := ⟨by have := (Finset.mem_Icc.mp hr).1; omega⟩
        calc
          _ = (∑ x ∈ T.filter (fun x ↦ m x = r), |c x|) * progressionDiscrepancy X r := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x hx
            rw [(Finset.mem_filter.mp hx).2]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcollision r hr) (WeightedBV.progressionDiscrepancy_nonneg X r)
      _ = _ := by simp only [WeightedBV.divisorWeightedMean, pow_zero, one_mul, Finset.mul_sum]
  have hbv := WeightedBV.divisorWeightedMean_M26 (by norm_num : (0 : ℕ) ≤ 3000000000000000000) hX
    (d := WeightedBV.bvMargin) le_rfl (by norm_num [WeightedBV.bvMargin]) Z (Nat.floor_le (by positivity))
  calc
    _ ≤ C * X ^ (1 - WeightedBV.bvMargin / 4) :=
      hmean.trans (mul_le_mul_of_nonneg_left hbv (by dsimp [C]; positivity))
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - WeightedBV.bvMargin / 4)) := by
      dsimp [C]
      exact (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [WeightedBV.bvMargin])

theorem fullBV_reduced_class_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {X : ℝ} (hNX : N ≤ X)
    (a : ∀ x : DivisorLabel sieveDimension, (ZMod (labelModulus A e x))ˣ) :
    (∑ x ∈ bvLabels A e N hN L R, |labelCoefficient A e N hN L R x| *
      |psiProgression ⌊X⌋₊ (labelModulus A e x) (a x : ZMod (labelModulus A e x)) -
        X / ((labelModulus A e x).totient : ℝ)|) ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  apply le_trans _ (fullBVProgressionError_M26 A e hD hN L R hNX)
  apply Finset.sum_le_sum
  intro x hx
  letI : NeZero (labelModulus A e x) := ⟨(labelModulus_pos A e N hN L R hx).ne'⟩
  exact mul_le_mul_of_nonneg_left (WeightedBV.residue_error_le_discrepancy X (labelModulus A e x) (a x)) (abs_nonneg _)

end

end Erdos287.PairPrimeMoment
