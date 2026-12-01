import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Fourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_interval_class_energy (q : ℕ) [NeZero q]
    (lower upper : ℤ) (a : ℂ) (B D : ℝ) (ha : ‖a‖ ≤ B)
    (R : ZMod q → ℂ) (E : ZMod q → ℝ)
    (hR : ∀ ξ, ‖R ξ‖ ^ 2 ≤ D ^ 2 * E ξ) :
    ‖a * ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q lower upper ξ * R ξ‖ ^ 2 ≤
      B ^ 2 * D ^ 2 * (3 + 2 * Real.log q) *
        ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) * E ξ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL : 0 ≤ 3 + 2 * Real.log q := by
    have hh := Real.log_nonneg hq
    linarith only [hh]
  have he : ‖∑ ξ : ZMod q, typeIISharedIntervalCoefficient q lower upper ξ * R ξ‖ ^ 2 ≤
      D ^ 2 * (3 + 2 * Real.log q) * ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) * E ξ := by
    calc
      _ ≤ (∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ)) *
          ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) * ‖R ξ‖ ^ 2 :=
        weighted_complex_sum_sq_le univ _ _ _ (fun ξ _ ↦ typeIISharedIntervalCoefficient_le lower upper ξ)
      _ ≤ (3 + 2 * Real.log q) * ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) * (D ^ 2 * E ξ) := by
        apply mul_le_mul neg_intervalFrequencyEnvelope_l1
        · apply sum_le_sum
          intro ξ hξ
          exact mul_le_mul_of_nonneg_left (hR ξ) (intervalFrequencyEnvelope_nonneg _)
        · exact sum_nonneg fun ξ hξ ↦ mul_nonneg (intervalFrequencyEnvelope_nonneg _) (sq_nonneg _)
        · exact hL
      _ = _ := by
        rw [mul_sum, mul_sum]
        apply sum_congr rfl
        intro ξ hξ
        ring
  calc
    _ = ‖a‖ ^ 2 * ‖∑ ξ : ZMod q, typeIISharedIntervalCoefficient q lower upper ξ * R ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    _ ≤ B ^ 2 * (D ^ 2 * (3 + 2 * Real.log q) *
        ∑ ξ : ZMod q, intervalFrequencyEnvelope q (-ξ) * E ξ) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) he (sq_nonneg _) (sq_nonneg B)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
