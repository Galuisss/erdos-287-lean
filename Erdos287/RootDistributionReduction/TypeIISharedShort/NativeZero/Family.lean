import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeZero.Point

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem sharedShortSmoothedProductSource_zero_family_M26 {N₀ b R V : ℝ}
    (hN₀ : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N₀) (hb : 0 ≤ b) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hbN : b ≤ N₀ ^ DITail.omega) (A : Finset ℕ) (Q Kt : ℕ) (hA : A ⊆ Ico Q (2 * Q))
    (Ns Hs : Finset ℕ) (Vr Y : ℕ) (hVr : 0 < Vr) (hNs : Ns ⊆ Ico Vr (2 * Vr))
    (hHs : Hs ⊆ Icc 1 Y) (hnN : ∀ n ∈ Ns, (n : ℝ) ≤ N₀ ^ (3 : ℕ))
    (hVrV : (Vr : ℝ) ≤ b * V)
    (D₀ C : ℕ → ℕ → ℕ → ℝ) (u v : ℕ → ℕ → ℕ → ℕ+)
    (K : ℕ → ℕ → ℕ → Finset ℕ) (Cs : ℕ → ℕ → ℕ → Finset ℕ+)
    (D J : ℕ → ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (τ z y : ℕ → ℕ → ℕ → ℝ) (scale : ℕ → ℕ → ℕ → ℤ)
    (hD₀ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, 1 ≤ D₀ q₁ q₂ t)
    (hC : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, 1 ≤ C q₁ q₂ t)
    (hDR : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, D₀ q₁ q₂ t ≤ b * R)
    (hCRV : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, C q₁ q₂ t ≤ b * R * V)
    (hscale : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, scale q₁ q₂ t ≠ 0)
    (hβ : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, ∀ n ∈ Ns, ‖β q₁ q₂ t n‖ ≤ N₀ ^ DITail.omega) :
    let Z := fun q₁ q₂ t ↦ sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) (D₀ q₁ q₂ t) (C q₁ q₂ t) (u q₁ q₂ t) (v q₁ q₂ t)
      (K q₁ q₂ t) {0} (Cs q₁ q₂ t) Ns Hs (D q₁ q₂ t) (J q₁ q₂ t) (β q₁ q₂ t)
      (τ q₁ q₂ t) (z q₁ q₂ t) (y q₁ q₂ t) (scale q₁ q₂ t)
    (∑ q₁ ∈ A, ∑ q₂ ∈ A, ∑ t ∈ Icc 1 Kt, ‖Z q₁ q₂ t‖) ≤
      N₀ ^ (8 * DITail.omega) * (Q : ℝ) ^ 2 * Kt * R ^ 2 * V ^ 2 * Y := by
  dsimp only
  have hN₀0 := pos_of_M26_quarter_le hN₀
  let E := N₀ ^ (8 * DITail.omega) * R ^ 2 * V ^ 2 * Y
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hcard : (A.card : ℝ) ≤ Q := by
    have hh : A.card ≤ Q := (card_le_card hA).trans_eq (by simp [two_mul])
    exact_mod_cast hh
  calc
    _ ≤ ∑ q₁ ∈ A, ∑ q₂ ∈ A, ∑ t ∈ Icc 1 Kt, E := by
      apply sum_le_sum
      intro q₁ hq₁
      apply sum_le_sum
      intro q₂ hq₂
      apply sum_le_sum
      intro t ht
      exact sharedShortSmoothedProductSource_zero_norm_M26 hN₀ (hD₀ q₁ hq₁ q₂ hq₂ t ht)
        (hC q₁ hq₁ q₂ hq₂ t ht) hb hR hV hbN (hDR q₁ hq₁ q₂ hq₂ t ht) (hCRV q₁ hq₁ q₂ hq₂ t ht)
        Ns Hs Vr Y hVr hNs hHs hnN hVrV (u q₁ q₂ t) (v q₁ q₂ t) (K q₁ q₂ t) (Cs q₁ q₂ t)
        (D q₁ q₂ t) (J q₁ q₂ t) (β q₁ q₂ t) (τ q₁ q₂ t) (z q₁ q₂ t) (y q₁ q₂ t)
        (scale q₁ q₂ t) (hscale q₁ hq₁ q₂ hq₂ t ht) (hβ q₁ hq₁ q₂ hq₂ t ht)
    _ = (A.card : ℝ) ^ 2 * Kt * E := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    _ ≤ (Q : ℝ) ^ 2 * Kt * E := by gcongr
    _ = _ := by dsimp only [E]; ring

end
end Erdos287.PairPrimeMoment
