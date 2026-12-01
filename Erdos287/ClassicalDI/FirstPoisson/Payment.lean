import Erdos287.ClassicalDI.FirstPoisson.Family
import Erdos287.ClassicalDI.Threshold.LegacyPayments

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset
open Erdos287.PairPrimeMoment

attribute [local irreducible] DICutoff.order ClassicalDI.M0

theorem firstPoisson_constant_le_exp :
    40 * cutoffScale ^ (1000 : ℕ) ≤ Real.exp 1000000 := by
  have hA : cutoffScale ≤ (10 : ℝ) ^ 22 := by norm_num [cutoffScale, DICutoff.order]
  have hlogA : Real.log cutoffScale ≤ 220 := by
    have hl := Real.log_le_log cutoffScale_pos hA
    rw [Real.log_pow] at hl
    have h10 : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
    norm_num at hl
    linarith
  apply (Real.log_le_log_iff (by positivity [cutoffScale_pos]) (Real.exp_pos _)).mp
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ cutoffScale_pos.ne'), Real.log_pow, Real.log_exp]
  have h40 : Real.log 40 ≤ 40 := Real.log_le_self (by norm_num)
  norm_num only [Nat.cast_ofNat]
  linarith

theorem firstPoisson_constant_payment {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    40 * cutoffScale ^ (1000 : ℕ) ≤ x ^ (1 / (10 : ℝ) ^ 12) :=
  (firstPoisson_constant_le_exp.trans Threshold.exp_oneMillion_le_spectralConstant).trans
    (Threshold.spectralConstant_le_tiny_power hx)

theorem naturalHeight_thousand_payment {x Hnat : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hH0 : 0 ≤ Hnat) (hH : Hnat ≤ x ^ (-(1 / 100 : ℝ))) :
    40 * cutoffScale ^ (1000 : ℕ) * Hnat ^ (1000 : ℕ) ≤ x ^ (-9 : ℝ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans (Real.log_le_self hx0.le)
  calc
    _ ≤ x ^ (1 / (10 : ℝ) ^ 12) * (x ^ (-(1 / 100 : ℝ))) ^ (1000 : ℕ) :=
      mul_le_mul (firstPoisson_constant_payment hx) (pow_le_pow_left₀ hH0 hH _)
        (by positivity) (by positivity)
    _ = x ^ (1 / (10 : ℝ) ^ 12 - 10) := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

theorem firstRootFamily_very_low_height {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x : ℝ} (hM : 0 < M)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(1 / 100 : ℝ))) :
    ‖∑ a ∈ S, C a * ∑' h : ℤ,
      if h = 0 then 0 else unitSingleRootFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * x ^ (-9 : ℝ) := by
  exact (firstRootFamily_tsum_bound S C hM q c V β 1000
    (by norm_num [DICutoff.order]) (by omega)).trans
    (mul_le_mul_of_nonneg_left
      (naturalHeight_thousand_payment hx (by positivity) hheight) (by positivity))

theorem firstRootFamily_truncation_very_low_height {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M x : ℝ} (hM : 0 < M)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hheight : (q : ℝ) / M ≤ x ^ (-(1 / 100 : ℝ)))
    (H : ℕ) (hH : 0 < H) :
    ‖(∑ a ∈ S, C a * ∑' h : ℤ, nonzeroFrequency M q (c a) V β h) -
      ∑ a ∈ S, C a * ∑ h ∈ DIPoisson.finiteFrequencies H, nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) * (x ^ (-9 : ℝ) / H) := by
  apply (firstRootFamily_truncation S C hM q c V β 1000
    (by norm_num [DICutoff.order]) (by omega) H hH).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right
    (show 20 * cutoffScale ^ (1000 : ℕ) ≤ 40 * cutoffScale ^ (1000 : ℕ) by
      nlinarith [pow_nonneg cutoffScale_pos.le (1000 : ℕ)]) (by positivity)).trans
    (naturalHeight_thousand_payment hx (by positivity) hheight)

theorem very_low_height_polynomial_payment {x cost : ℝ}
    (hx : 1 ≤ x) (hcost : cost ≤ x ^ (8 : ℝ)) :
    cost * x ^ (-9 : ℝ) ≤ x ^ (-1 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ x ^ (8 : ℝ) * x ^ (-9 : ℝ) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

end
end Erdos287.ClassicalDI.FirstPoisson
