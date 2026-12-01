import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.Height
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.NormalizedTail
import Erdos287.DIThreshold

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero
attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_pair_product_frequency_tail_M26 {N M Y B : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM1 : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ))
    (hY : 0 < Y) (hB0 : 0 ≤ B) (hB : B ≤ N ^ (2 : ℕ)) (L R : ℝ)
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hperiod : (Nat.lcm q₁ q₂ : ℝ) ≤ B) (hmn : M * ((m : ℝ) + n) ≤ 10 * Y) :
    let w := Y * N ^ (-typeISmoothingExponent)
    let ψ := pairProductSchwartz DICutoff.order DICutoff.order
      (show 0 < M from zero_lt_one.trans_le hM1) w L R w L R m n
    let H := typeIISharedFrequencyHeight N M B
    ‖(∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h‖ ≤ N ^ (-90 : ℝ) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hw : 0 < Y * N ^ (-typeISmoothingExponent) := mul_pos hY (Real.rpow_pos_of_pos hN0 _)
  have hH := typeIISharedFrequencyHeight_two hN1 M B
  have hH0 : 0 ≤ typeIISharedFrequencyHeight N M B := (by norm_num : (0 : ℝ) ≤ 2).trans hH
  have hHu := typeIISharedFrequencyHeight_upper_M26 hN hM1 hB0 hB
  have hD : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hD1 : (1 : ℝ) ≤ Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hC0 : 0 ≤ pairWindowDerivativeScale DICutoff.order DICutoff.order M
      (Y * N ^ (-typeISmoothingExponent)) m n := by unfold pairWindowDerivativeScale; positivity
  have hratio := typeIISharedFrequencyHeight_ratio hN1 hM hD hperiod hC0
    (typeIIShared_pair_window_scale_M26 hN hM hY m n hmn)
  have hpow := pow_le_pow_left₀
    (div_nonneg (mul_nonneg hC0 hD.le) (mul_nonneg hM.le hH0)) hratio DICutoff.order
  have hpoweq : (N ^ (-DITail.omega)) ^ DICutoff.order =
      N ^ (-(DICutoff.order : ℝ) / (10 : ℝ) ^ 18) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    unfold DITail.omega
    ring
  rw [hpoweq] at hpow
  have hpre : 20 * M / (Nat.lcm q₁ q₂ : ℝ) * typeIISharedFrequencyHeight N M B ≤
      20 * N ^ (6 : ℕ) := by
    have hfirst := (div_le_self (show 0 ≤ 20 * M by positivity) hD1).trans
      (mul_le_mul_of_nonneg_left hMx (by norm_num : (0 : ℝ) ≤ 20))
    have hh := mul_le_mul hfirst hHu hH0 (by positivity : (0 : ℝ) ≤ 20 * N ^ (3 : ℕ))
    convert hh using 1 <;> ring
  have h20 : (20 : ℝ) ≤ N :=
    ((by norm_num : (20 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 hN)).trans
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])).trans_eq (Real.rpow_one N))
  apply (typeIIShared_pair_product_normalized_tail DICutoff.order DICutoff.order DICutoff.order
    (by norm_num [DICutoff.order]) (Nat.le_succ _) (Nat.le_succ _)
    hM hw L R q₁ q₂ c₁ c₂ m n hc₁ hc₂ hH).trans
  calc
    _ ≤ (20 * N ^ (6 : ℕ)) * N ^ (-(DICutoff.order : ℝ) / (10 : ℝ) ^ 18) :=
      mul_le_mul hpre hpow (by positivity) (by positivity)
    _ = 20 * N ^ (6 - (DICutoff.order : ℝ) / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_natCast N 6, mul_assoc, ← Real.rpow_add hN0]
      congr 2
      ring
    _ ≤ _ := DIThreshold.tail_power_budget_M26 hN (by norm_num [DICutoff.order]) h20

end
end Erdos287.PairPrimeMoment
