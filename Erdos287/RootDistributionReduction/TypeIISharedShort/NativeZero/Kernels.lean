import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.WZero.Gamma

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem typeIIShared_native_r_sum_norm {D : ℝ} (hD : 1 ≤ D)
    (c v : ℕ+) (u : ℕ) (w : ℤ) :
    ‖∑' r : ℤ, typeISecondNativeKernel c v u w r *
      DICutoff.schwartzPhi DICutoff.order ((r : ℝ) / D)‖ ≤ 7 * D := by
  rw [typeISecondNativeKernel_cutoff_finite_nat (zero_lt_one.trans_le hD)]
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌈5 * D⌉₊, ‖typeIFirstNativeKernel c (u * n) v w *
        DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 0 ⌈5 * D⌉₊, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, ← typeISecondNativeKernel_nat c v u n w]
      exact mul_le_one₀ (typeISecondNativeKernel_norm_le_one c v u w n)
        (norm_nonneg _) (typeISecondWZero_phi_norm _)
    _ = (⌈5 * D⌉₊ : ℝ) + 1 := by simp
    _ ≤ _ := by linarith only [Nat.ceil_lt_add_one (by linarith only [hD] : 0 ≤ 5 * D), hD]

theorem typeIIShared_native_rc_sum_norm {D C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (v : ℕ+) (u : ℕ) (w : ℤ) (Cs : Finset ℕ+) :
    ‖∑ c ∈ Cs, DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c v u w r *
        DICutoff.schwartzPhi DICutoff.order ((r : ℝ) / D)‖ ≤ 100 * C * D := by
  have hp (c : ℕ+) : ‖DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c v u w r *
        DICutoff.schwartzPhi DICutoff.order ((r : ℝ) / D)‖ ≤
      if (c : ℝ) ≤ 5 * C then 7 * D else 0 := by
    by_cases hc : (c : ℝ) ≤ 5 * C
    · rw [ite_eq_left hc, norm_mul]
      exact (mul_le_mul (typeISecondWZero_phi_norm _) (typeIIShared_native_r_sum_norm hD c v u w)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · rw [ite_eq_right hc, typeISecondTail_phi_zero (zero_lt_one.trans_le hC) c hc,
        zero_mul, norm_zero]
  have hcard : ((Cs.filter (fun c : ℕ+ ↦ (c : ℝ) ≤ 5 * C)).card : ℝ) ≤ 5 * C :=
    DIZeroFrequency.card_pnat_le _ (by linarith only [hC]) (fun c hc ↦ (mem_filter.mp hc).2)
  calc
    _ ≤ ∑ c ∈ Cs, ‖DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
        ∑' r : ℤ, typeISecondNativeKernel c v u w r *
          DICutoff.schwartzPhi DICutoff.order ((r : ℝ) / D)‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ Cs, if (c : ℝ) ≤ 5 * C then 7 * D else 0 := sum_le_sum fun c hc ↦ hp c
    _ = ((Cs.filter (fun c : ℕ+ ↦ (c : ℝ) ≤ 5 * C)).card : ℝ) * (7 * D) := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (5 * C) * (7 * D) := mul_le_mul_of_nonneg_right hcard (by linarith only [hD])
    _ ≤ _ := by nlinarith only [mul_nonneg (by linarith only [hC] : 0 ≤ C) (by linarith only [hD] : 0 ≤ D)]

end
end Erdos287.PairPrimeMoment
