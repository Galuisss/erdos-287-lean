import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeZero.Kernels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeBlock
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ZeroColumn

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem sharedShortSmoothedProductSource_zero_norm {D₀ C : ℝ} (hD₀ : 1 ≤ D₀) (hC : 1 ≤ C)
    (u v : ℕ+) (K : Finset ℕ) (Cs : Finset ℕ+)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (hscale : scale ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hβ : ∀ n ∈ N, ‖β n‖ ≤ B) :
    ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D₀ C u v K {0} Cs N H D J β τ z y scale‖ ≤
      100 * C * D₀ * B ^ 2 * (typeIISharedZeroCount N H : ℝ) := by
  unfold sharedShortSmoothedProductSource
  simp only [sum_singleton]
  calc
    _ ≤ ∑ k ∈ K, ‖sharedShortProductColumn N H D J β τ z y scale k 0 *
        ∑ c ∈ Cs, DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
          ∑' r : ℤ, typeISecondNativeKernel c v ((u : ℕ) * k) 0 r *
            DICutoff.schwartzPhi DICutoff.order ((r : ℝ) / D₀)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ K, ‖sharedShortProductColumn N H D J β τ z y scale k 0‖ * (100 * C * D₀) := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (typeIIShared_native_rc_sum_norm hD₀ hC v ((u : ℕ) * k) 0 Cs)
        (norm_nonneg _)
    _ = (100 * C * D₀) * ∑ k ∈ K, ‖sharedShortProductColumn N H D J β τ z y scale k 0‖ := by
      rw [← sum_mul]
      ring
    _ ≤ (100 * C * D₀) * (B ^ 2 * (typeIISharedZeroCount N H : ℝ)) :=
      mul_le_mul_of_nonneg_left (sharedShortProductColumn_zero_norm_sum_le N H D J β τ z y scale hscale K B hB hβ)
        (by positivity)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
