import Erdos287.RootDistributionReduction.DoubleRootPoisson
import Erdos287.DITail.Cell
import Erdos287.DITail.SquareTail
import Erdos287.DITail.Physical
import Erdos287.DIThreshold

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Finset
open scoped SchwartzMap FourierTransform

/-- Absolute tail of the actual merged-root Poisson series. -/
theorem doubleRootCutoffCount_tail_bound (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j)
    {M H Y : ℝ} (hM : 0 < M) (hH : 2 ≤ H) (hY : 0 ≤ Y) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hqM : (Nat.lcm q₁ q₂ : ℝ) / M ≤ H * Y) :
    ‖doubleRootCutoffCount M q₁ q₂ a₁ a₂ -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, doubleRootFrequency M q₁ q₂ a₁ a₂ h)‖ ≤
        20 * (M / (Nat.lcm q₁ q₂ : ℝ)) * (16 * (DICutoff.order + 1 : ℝ)) ^ j * Y ^ j * H := by
  classical
  let K := 5 * (M / (Nat.lcm q₁ q₂ : ℝ)) * (16 * (DICutoff.order + 1 : ℝ)) ^ j * Y ^ j * H ^ 2
  have hL : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos hq₁ hq₂
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖doubleRootFrequency M q₁ q₂ a₁ a₂ h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith only [hH])).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold doubleRootFrequency
    split_ifs
    · rw [norm_smul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (div_pos hM hL)]
      exact (mul_le_mul_of_nonneg_left
        (DITail.scaled_fourier_tail_bound DICutoff.order j hj hj2 hM hL (by linarith only [hH]) hY hqM hh)
        (div_pos hM hL).le).trans_eq (by dsimp [K]; ring)
    · rw [norm_zero]
      exact mul_nonneg hK (by positivity)
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ‖doubleRootFrequency M q₁ q₂ a₁ a₂ h.val‖ :=
      doubleRootCutoffCount_truncation_norm hM q₁ q₂ a₁ a₂ hq₁ hq₂ ⌊H⌋₊
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (doubleRootFrequency_summable_norm hM q₁ q₂ a₁ a₂ hq₁ hq₂ |>.subtype _).tsum_le_tsum hpoint (hs.mul_left K)
    _ = K * ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (DITail.real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp; ring

def doubleRootHeight (N M : ℝ) (q₁ q₂ : ℕ) : ℝ := DITail.height N 1 (Nat.lcm q₁ q₂) M

theorem doubleRootHeight_scaled {N M : ℝ} (hN : 1 ≤ N) (hM : 0 < M) (q₁ q₂ : ℕ) :
    (Nat.lcm q₁ q₂ : ℝ) / M ≤ doubleRootHeight N M q₁ q₂ * N ^ (-DITail.omega) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hcancel : N ^ DITail.omega * N ^ (-DITail.omega) = 1 := by rw [← Real.rpow_add hN0]; simp
  have heq : doubleRootHeight N M q₁ q₂ * N ^ (-DITail.omega) =
      10 * max 1 ((Nat.lcm q₁ q₂ : ℝ) / M) := by
    unfold doubleRootHeight DITail.height
    rw [one_mul]
    calc
      _ = (10 * max 1 ((Nat.lcm q₁ q₂ : ℝ) / M)) * (N ^ DITail.omega * N ^ (-DITail.omega)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [heq]
  have hmax : (1 : ℝ) ≤ max 1 ((Nat.lcm q₁ q₂ : ℝ) / M) := le_max_left _ _
  have hh := le_max_right (1 : ℝ) ((Nat.lcm q₁ q₂ : ℝ) / M)
  linarith only [hmax, hh]

theorem doubleRootHeight_length {N M : ℝ} (hN : 1 ≤ N) (hM : 0 < M) (hMN : M ≤ N)
    (q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (M / (Nat.lcm q₁ q₂ : ℝ)) * doubleRootHeight N M q₁ q₂ ≤ 10 * N ^ DITail.omega * N := by
  have hL : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos hq₁ hq₂
  have hL1 : (1 : ℝ) ≤ Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos hq₁ hq₂
  have hratio : M / (Nat.lcm q₁ q₂ : ℝ) ≤ N := (div_le_self hM.le hL1).trans hMN
  have heq : (M / (Nat.lcm q₁ q₂ : ℝ)) * max 1 ((Nat.lcm q₁ q₂ : ℝ) / M) =
      max (M / (Nat.lcm q₁ q₂ : ℝ)) 1 := by
    rw [mul_max_of_nonneg _ _ (div_pos hM hL).le, mul_one]
    congr 1
    field_simp
  unfold doubleRootHeight DITail.height
  rw [one_mul]
  calc
    _ = (10 * N ^ DITail.omega) * ((M / (Nat.lcm q₁ q₂ : ℝ)) * max 1 ((Nat.lcm q₁ q₂ : ℝ) / M)) := by ring
    _ = (10 * N ^ DITail.omega) * max (M / (Nat.lcm q₁ q₂ : ℝ)) 1 := by rw [heq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le hratio hN) (by positivity)

attribute [local irreducible] sieveDimension M26

theorem doubleRootCutoffCount_tail_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ a₁ a₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ‖doubleRootCutoffCount M q₁ q₂ a₁ a₂ -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
        doubleRootFrequency M q₁ q₂ a₁ a₂ h)‖ ≤ N ^ (-90 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let H := doubleRootHeight N M q₁ q₂
  have hH : 2 ≤ H := DITail.height_ge_two hN1
  have hraw := doubleRootCutoffCount_tail_bound DICutoff.order (Nat.le_succ _)
    (by norm_num [DICutoff.order]) hM0 hH (Real.rpow_nonneg hN0.le (-DITail.omega)) q₁ q₂ a₁ a₂ hq₁ hq₂
    (doubleRootHeight_scaled hN1 hM0 q₁ q₂)
  have hlength := doubleRootHeight_length hN1 hM0 hMN q₁ q₂ hq₁ hq₂
  have hC0 : 0 ≤ (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order := by positivity
  have hA := DIThreshold.cutoff_constant_le_M26 hN (j := DICutoff.order) (le_refl _)
  have hpay := DIThreshold.tail_power_budget_M26 hN (j := DICutoff.order) (le_refl _) hA
  generalize (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order = C at hraw hC0 hA hpay
  have hpow : (N ^ (-DITail.omega)) ^ DICutoff.order * N ^ DITail.omega * N =
      N ^ (1 + DITail.omega - DITail.omega * (DICutoff.order : ℝ)) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    calc
      _ = N ^ ((-DITail.omega) * (DICutoff.order : ℝ) + DITail.omega) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (((-DITail.omega) * (DICutoff.order : ℝ) + DITail.omega) + 1) := (Real.rpow_add hN0 _ _).symm
      _ = _ := by congr 1; ring
  have hpay' : 100000 * C * N ^ (6 - DITail.omega * (DICutoff.order : ℝ)) ≤ N ^ (-90 : ℝ) := by
    have heq : 6 - DITail.omega * (DICutoff.order : ℝ) = 6 - (DICutoff.order : ℝ) / (10 : ℝ) ^ 18 := by
      unfold DITail.omega
      ring
    simpa only [heq, show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  calc
    _ ≤ 20 * C * (N ^ (-DITail.omega)) ^ DICutoff.order * ((M / (Nat.lcm q₁ q₂ : ℝ)) * H) := by
      convert hraw using 1 <;> ring
    _ ≤ 20 * C * (N ^ (-DITail.omega)) ^ DICutoff.order * (10 * N ^ DITail.omega * N) :=
      mul_le_mul_of_nonneg_left hlength (by positivity)
    _ = 200 * C * N ^ (1 + DITail.omega - DITail.omega * (DICutoff.order : ℝ)) := by rw [← hpow]; ring
    _ ≤ 100000 * C * N ^ (6 - DITail.omega * (DICutoff.order : ℝ)) :=
      mul_le_mul (by nlinarith only [hC0] : 200 * C ≤ 100000 * C)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [DITail.omega_le_one]))
        (by positivity) (by positivity)
    _ ≤ _ := hpay'

end

end Erdos287.PairPrimeMoment
