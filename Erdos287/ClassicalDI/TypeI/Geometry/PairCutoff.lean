import Erdos287.ClassicalDI.TypeI.PairInterval
import Erdos287.ClassicalDI.TypeI.Geometry.FirstCutoff
import Erdos287.ClassicalDI.Dispersion.FirstHeightGeometry
import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Scalar
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Counts

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

def firstPairModulusCap {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock mainBlock : ℕ) : ℕ :=
  4 * (A.primeSlopes (e (.inl 0)) * modulus A) * 2 ^ auxBlock * 2 ^ mainBlock

def firstPairCutoff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N M : ℝ) (auxBlock mainBlock : ℕ) : ℝ :=
  typeIPowerHeight N M (firstPairModulusCap A e auxBlock mainBlock)

theorem firstPairModulusCap_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (auxBlock mainBlock : ℕ) {short aux r : ℕ}
    (hp : (r * short, aux) ∈ actualTypeIPairCarrier e N hN auxBlock mainBlock) :
    firstLabelModulus A e short aux r ≤ firstPairModulusCap A e auxBlock mainBlock := by
  obtain ⟨hq, ha⟩ := mem_product.mp hp
  have hq0 : 0 < r * short := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have ha0 : 0 < aux := (retainedLabelCarrier_bounds e hN (mem_filter.mp ha).1).1
  have hqb := (dyadicSlice_positive_bounds _ hq hq0).2.le
  have hab := (dyadicSlice_positive_bounds _ ha ha0).2.le
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left (A.primeSlopes (e (.inl 0)) * modulus A)
    hab) hqb
  convert hh using 1 <;> simp only [firstLabelModulus, firstPairModulusCap, pow_succ] <;> ring

theorem firstPairModulusCap_power_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (auxBlock mainBlock : ℕ) :
    (firstPairModulusCap A e auxBlock mainBlock : ℝ) ≤
      x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 2 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hx0 := zero_lt_one.trans hx1
  have hf : (A.primeSlopes (e (.inl 0)) : ℝ) * modulus A ≤ x ^ DITail.omega :=
    (Dispersion.fixed_modulus_le_omega A hD hN _).trans
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [DITail.omega]))
  have h4 : (4 : ℝ) ≤ x ^ DITail.omega :=
    (by norm_num : (4 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power (hN.trans hNx))
  calc
    _ = 4 * ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) *
        (x ^ dyadicLabelExponent x auxBlock) * (x ^ dyadicLabelExponent x mainBlock) := by
      simp only [firstPairModulusCap, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        rpow_dyadicLabelExponent hx1]
    _ ≤ x ^ DITail.omega * x ^ DITail.omega *
        (x ^ dyadicLabelExponent x auxBlock) * (x ^ dyadicLabelExponent x mainBlock) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring

theorem firstPrefix_modulus_le_cap {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (auxBlock mainBlock T S : ℕ) {l : FirstLabel}
    (hl : l ∈ firstPrefixLabels e N hN (actualTypeIPairCarrier e N hN auxBlock mainBlock) T S) :
    firstLabelModulus A e l.1 l.2.1 l.2.2 ≤ firstPairModulusCap A e auxBlock mainBlock :=
  firstPairModulusCap_bound A e N hN auxBlock mainBlock (mem_filter.mp hl).2

theorem firstPrefix_cutoff_dominates {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ} (hN : 1 < N) (hM : 0 < M)
    (auxBlock mainBlock T S : ℕ) {l : FirstLabel}
    (hl : l ∈ firstPrefixLabels e N hN (actualTypeIPairCarrier e N hN auxBlock mainBlock) T S) :
    typeIPowerHeight N M (firstLabelModulus A e l.1 l.2.1 l.2.2) ≤
      firstPairCutoff A e N M auxBlock mainBlock := by
  apply typeIPowerHeight_mono_modulus (zero_lt_one.trans hN).le hM
  exact_mod_cast firstPrefix_modulus_le_cap A e N hN auxBlock mainBlock T S hl

theorem firstPairCutoff_power_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M m : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hM : x ^ m ≤ M) (auxBlock mainBlock : ℕ) :
    firstPairCutoff A e N M auxBlock mainBlock ≤
      x ^ (max 0 (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock - m) +
        2 * typeISmoothingExponent + 4 * DITail.omega) :=
  firstUniformCutoff_bound hN hNx hM (firstPairModulusCap_power_M0 A e hD hN hNx auxBlock mainBlock)

theorem firstPairModulusCap_size_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (auxBlock mainBlock : ℕ)
    (h : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    (firstPairModulusCap A e auxBlock mainBlock : ℝ) ≤ N ^ (11 / 20 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx0 := hN0.trans_le hNx
  have hx1 := hN1.trans hNx
  have he : dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 2 * DITail.omega ≤
      b + 2 * δ + 2 * DITail.omega := by linarith only [h.theta_hi, h.xi_hi]
  calc
    _ ≤ x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 2 * DITail.omega) :=
      firstPairModulusCap_power_M0 A e hD hN hNx auxBlock mainBlock
    _ ≤ x ^ (b + 2 * δ + 2 * DITail.omega) := Real.rpow_le_rpow_of_exponent_le hx1 he
    _ ≤ (N ^ (1 + 2 * DITail.omega)) ^ (b + 2 * δ + 2 * DITail.omega) :=
      Real.rpow_le_rpow hx0.le hxN (by norm_num [b, δ, DITail.omega])
    _ = N ^ ((1 + 2 * DITail.omega) * (b + 2 * δ + 2 * DITail.omega)) :=
      (Real.rpow_mul hN0.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [b, δ, DITail.omega])

theorem firstPairCutoff_size_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (hM : 1 ≤ M) (auxBlock mainBlock : ℕ)
    (h : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    firstPairCutoff A e N M auxBlock mainBlock ≤ N ^ (3 / 5 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hQ := firstPairModulusCap_size_M0 A e hD hN hNx hxN auxBlock mainBlock h
  have h2 : (2 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)
  have hmax : max 1 ((firstPairModulusCap A e auxBlock mainBlock : ℝ) / M) ≤ N ^ (11 / 20 : ℝ) :=
    max_le (Real.one_le_rpow hN1 (by norm_num)) ((div_le_self (Nat.cast_nonneg _) hM).trans hQ)
  unfold firstPairCutoff typeIPowerHeight
  calc
    _ ≤ N ^ DITail.omega * N ^ (2 * typeISmoothingExponent + DITail.omega) * N ^ (11 / 20 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hmax
        (le_trans zero_le_one (le_max_left _ _)) (by positivity)
    _ = N ^ (11 / 20 + 2 * typeISmoothingExponent + 2 * DITail.omega) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

theorem firstPairCutoff_card_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (hM : 1 ≤ M) (auxBlock mainBlock : ℕ)
    (h : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    ((dyadicSlices (Icc 1 ⌊firstPairCutoff A e N M auxBlock mainBlock⌋₊)).card : ℝ) ≤
      N ^ DITail.omega := by
  apply dyadicSlices_Icc_card_budget_M26 (Threshold.legacy_quarter_le hN)
  have hY0 : 0 ≤ firstPairCutoff A e N M auxBlock mainBlock :=
    (by norm_num : (0 : ℝ) ≤ 2).trans
      (typeIPowerHeight_ge_two (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le)
  apply (Nat.floor_le hY0).trans
  apply (firstPairCutoff_size_M0 A e hD hN hNx hxN hM auxBlock mainBlock h).trans
  exact (Real.rpow_le_rpow_of_exponent_le
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num)).trans_eq (Real.rpow_natCast N 2)

theorem firstPrefix_very_low_height_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M m : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hM : x ^ m ≤ M) (auxBlock mainBlock T S : ℕ)
    (hm : dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100 < m)
    {l : FirstLabel}
    (hl : l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock) T S) :
    (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) / M ≤ N ^ (-(99 / 10000 : ℝ)) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hm0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) m).trans_le hM
  have hmod := firstPairModulusCap_power_M0 A e hD hN hNx auxBlock mainBlock
  have hlabel : (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ firstPairModulusCap A e auxBlock mainBlock :=
    by exact_mod_cast firstPrefix_modulus_le_cap A e N _ auxBlock mainBlock T S hl
  have hmod' : (firstPairModulusCap A e auxBlock mainBlock : ℝ) ≤
      x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 2 / (10 : ℝ) ^ 18) := by
    simpa only [DITail.omega, mul_one_div] using hmod
  apply (Dispersion.very_low_first_height hx1 hM (hlabel.trans hmod') hm).trans
  exact Real.rpow_le_rpow_of_nonpos (Threshold.pos_of_quarter_le hN) hNx (by norm_num)

end
end Erdos287.ClassicalDI.TypeI
