import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeZero.Source
import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeZero.Budget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.M26

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem sharedShortSmoothedProductSource_zero_norm_M26 {N₀ D₀ C b R V : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀) (hD₀ : 1 ≤ D₀) (hC : 1 ≤ C)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hV : 0 ≤ V) (hbN : b ≤ N₀ ^ DITail.omega)
    (hDR : D₀ ≤ b * R) (hCRV : C ≤ b * R * V)
    (Ns Hs : Finset ℕ) (Vr Y : ℕ) (hVr : 0 < Vr) (hNs : Ns ⊆ Ico Vr (2 * Vr))
    (hHs : Hs ⊆ Icc 1 Y) (hnN : ∀ n ∈ Ns, (n : ℝ) ≤ N₀ ^ (3 : ℕ))
    (hVrV : (Vr : ℝ) ≤ b * V)
    (u v : ℕ+) (K : Finset ℕ) (Cs : Finset ℕ+) (D J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (hscale : scale ≠ 0)
    (hβ : ∀ n ∈ Ns, ‖β n‖ ≤ N₀ ^ DITail.omega) :
    ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D₀ C u v K {0} Cs Ns Hs D J β τ z y scale‖ ≤
      N₀ ^ (8 * DITail.omega) * R ^ 2 * V ^ 2 * Y := by
  have hzero : (typeIISharedZeroCount Ns Hs : ℝ) ≤
      N₀ ^ (2 * DITail.omega) * Vr * Y := by
    simpa only [DITail.omega, mul_one_div] using typeIISharedZeroCount_M26 hN₀ Ns Hs Vr Y hVr hNs hHs hnN
  apply (sharedShortSmoothedProductSource_zero_norm hD₀ hC u v K Cs Ns Hs D J β τ z y scale hscale
    (N₀ ^ DITail.omega) (Real.rpow_nonneg (pos_of_M26_quarter_le hN₀).le _) hβ).trans
  calc
    _ ≤ 100 * C * D₀ * (N₀ ^ DITail.omega) ^ 2 *
        (N₀ ^ (2 * DITail.omega) * Vr * Y) := mul_le_mul_of_nonneg_left hzero (by positivity)
    _ ≤ _ := typeIIShared_native_zero_budget_M26 hN₀ (by linarith only [hD₀]) (by linarith only [hC])
      hb hR hV (Nat.cast_nonneg Vr) (Nat.cast_nonneg Y) hbN hDR hCRV hVrV

end
end Erdos287.PairPrimeMoment
