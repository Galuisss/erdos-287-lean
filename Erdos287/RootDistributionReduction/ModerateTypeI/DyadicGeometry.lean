import Erdos287.RootDistributionReduction.ModerateTypeI.BVAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def dyadicLabelExponent (x : ℝ) (b : ℕ) : ℝ := (b : ℝ) * Real.log 2 / Real.log x

def gammaDyadicSigma (auxBlock mainBlock primeBlock : ℕ) : ℝ :=
  DispersionExponents.sigma
    (dyadicLabelExponent (FactorableUpper.dyadicUpper primeBlock) auxBlock)
    (dyadicLabelExponent (FactorableUpper.dyadicUpper primeBlock) mainBlock)

theorem rpow_dyadicLabelExponent {x : ℝ} (hx : 1 < x) (b : ℕ) :
    x ^ dyadicLabelExponent x b = (2 : ℝ) ^ b := by
  rw [dyadicLabelExponent, Real.rpow_def_of_pos (by linarith : 0 < x),
    mul_comm (Real.log x), div_mul_cancel₀ _ (Real.log_pos hx).ne']
  rw [← Real.log_pow, Real.exp_log (by positivity : (0 : ℝ) < 2 ^ b)]

theorem dyadicSlice_positive_bounds (S : Finset ℕ) {b m : ℕ} (hm : m ∈ dyadicSlice S b)
    (hm0 : 0 < m) : 2 ^ b ≤ m ∧ m < 2 ^ (b + 1) := by
  have hi := (mem_filter.mp hm).2
  change Nat.log 2 m = b at hi
  rw [← hi]
  exact ⟨Nat.pow_log_le_self 2 hm0.ne', Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m⟩

theorem dyadicSlice_power_bounds {x : ℝ} (hx : 1 < x) (S : Finset ℕ) {b m : ℕ}
    (hm : m ∈ dyadicSlice S b) (hm0 : 0 < m) :
    x ^ dyadicLabelExponent x b ≤ m ∧ (m : ℝ) < 2 * x ^ dyadicLabelExponent x b := by
  rw [rpow_dyadicLabelExponent hx]
  have hh := dyadicSlice_positive_bounds S hm hm0
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast (by simpa only [pow_succ, mul_comm] using hh.2)⟩

theorem dyadicLabelExponent_nonneg {x : ℝ} (hx : 1 < x) (b : ℕ) :
    0 ≤ dyadicLabelExponent x b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (by norm_num))) (Real.log_pos hx).le

theorem dyadicLabelExponent_le {N x α : ℝ} (hN0 : 0 ≤ N) (hx : 1 < x) (hNx : N ≤ x)
    (hα : 0 ≤ α) (S : Finset ℕ) {b m : ℕ} (hm : m ∈ dyadicSlice S b) (hm0 : 0 < m)
    (hmN : (m : ℝ) ≤ N ^ α) : dyadicLabelExponent x b ≤ α := by
  apply (Real.rpow_le_rpow_left_iff hx).mp
  exact (dyadicSlice_power_bounds hx S hm hm0).1.trans
    (hmN.trans (Real.rpow_le_rpow hN0 hNx hα))

attribute [local irreducible] sieveDimension M26

theorem retainedLabelCarrier_actual_bounds {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) {aux : ℕ}
    (haux : aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N hN).support) :
    0 < aux ∧ (aux : ℝ) ≤ N ^ (2 * sieveDelta) := by
  refine ⟨retainedLabelCarrier_pos _ (fun d hd ↦ (sieveMarkedCoefficients_support e hN hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  exact retained_merged_label_bound e hN hh.1 hh.2

theorem primeDyadicUpper_bounds_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L R t block : ℕ}
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hb : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)) :
    N ≤ (FactorableUpper.dyadicUpper block : ℝ) ∧
      (FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  obtain ⟨m, hm, hi⟩ := mem_image.mp hb
  have hm0 : 0 < m := by have hh := (mem_Ioc.mp hm).1; omega
  have hmSlice : m ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block := mem_filter.mpr ⟨hm, hi⟩
  have hbounds := dyadicSlice_positive_bounds _ hmSlice hm0
  have hxlo : N ≤ (m : ℝ) := hNL.trans (by exact_mod_cast
    ((primeForm_gt_variable A (e (.inl 0)) L).le.trans (mem_Ioc.mp hm).1.le))
  have hmhi : (m : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (m : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast (mem_Ioc.mp hm).2.trans htt).trans
      (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  have hxhi : (FactorableUpper.dyadicUpper block : ℝ) ≤ 2 * (m : ℝ) := by
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (by nlinarith only [hbounds.1] : 2 ^ block * 2 ≤ 2 * m)
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  refine ⟨hxlo.trans (by exact_mod_cast hbounds.2.le), ?_⟩
  calc
    _ ≤ 2 * N ^ (1 + 1 / (10 : ℝ) ^ 18) := hxhi.trans (mul_le_mul_of_nonneg_left hmhi (by norm_num))
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 + 1 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem gammaDyadicPair_exponent_bounds {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
    0 ≤ dyadicLabelExponent x auxBlock ∧ dyadicLabelExponent x auxBlock ≤ 2 * sieveDelta ∧
      0 ≤ dyadicLabelExponent x mainBlock ∧ dyadicLabelExponent x mainBlock ≤ DispersionExponents.level := by
  have hN0 := pos_of_M26_quarter_le hN
  have hx := (one_lt_of_M26_quarter_le hN).trans_le hNx
  obtain ⟨hq, haux⟩ := mem_product.mp hp
  have hqb := gammaTypeICarrier_bounds hN0 (mem_filter.mp hq).1
  have hab := retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) (mem_filter.mp haux).1
  exact ⟨dyadicLabelExponent_nonneg hx _,
    dyadicLabelExponent_le hN0.le hx hNx (by norm_num [sieveDelta]) _ haux hab.1 hab.2,
    dyadicLabelExponent_nonneg hx _,
    dyadicLabelExponent_le hN0.le hx hNx (by norm_num [DispersionExponents.level]) _ hq hqb.1 hqb.2.2.1⟩

end

end Erdos287.PairPrimeMoment
