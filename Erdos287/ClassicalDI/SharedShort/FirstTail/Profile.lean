import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.PointPayment

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset MeasureTheory PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

/-- Every required physical derivative is paid on the original two moving cutoffs. -/
theorem actual_pair_window_derivative_M0 {N M Y : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (L R : ℝ) (m n j : ℕ) (hj : j ≤ DICutoff.order + 1)
    (hmn : M * ((m : ℝ) + n) ≤ 10 * Y) :
    let w := Y * N ^ (-typeISmoothingExponent)
    let ψ := pairProductSchwartz DICutoff.order DICutoff.order hM w L R w L R m n
    M ^ j * (∫ u : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) u‖) ≤
      5 * M * (N ^ (typeISmoothingExponent + DITail.omega)) ^ j := by
  dsimp only
  have hN0 := Threshold.pos_of_quarter_le hN
  have hw : 0 < Y * N ^ (-typeISmoothingExponent) := mul_pos hY (Real.rpow_pos_of_pos hN0 _)
  apply (pairProductSchwartz_normalized_l1 DICutoff.order DICutoff.order j hj hj hM hw L R m n).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold pairWindowDerivativeScale; positivity)
      (typeIIShared_pair_window_scale_M26 (Threshold.legacy_quarter_le hN) hM hY m n hmn) j) (by positivity)

/-- The actual period and physical derivative cost retain the natural Fourier-height gain. -/
theorem actual_pair_window_natural_gain_M0 {N M Y B : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (L R : ℝ) (q₁ q₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hperiod : (Nat.lcm q₁ q₂ : ℝ) ≤ B) (hmn : M * ((m : ℝ) + n) ≤ 10 * Y) :
    pairWindowDerivativeScale DICutoff.order DICutoff.order M
      (Y * N ^ (-typeISmoothingExponent)) m n * (Nat.lcm q₁ q₂ : ℝ) /
        (M * typeIISharedFrequencyHeight N M B) ≤ N ^ (-DITail.omega) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hD : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  exact typeIISharedFrequencyHeight_ratio hN1 hM hD hperiod
    (by unfold pairWindowDerivativeScale; positivity)
    (typeIIShared_pair_window_scale_M26 (Threshold.legacy_quarter_le hN) hM hY m n hmn)

end
end Erdos287.ClassicalDI.SharedShort
