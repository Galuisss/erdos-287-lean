import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIWF

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem wfShortScale_coarse_bound {N x ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) {θ ξ : ℝ} (hblock : Block θ ξ)
    (hν0 : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (c : ℕ)
    (hS : wfShortScale c ≤ x ^ (ν - τ)) : wfShortScale c ≤ N ^ (13 / 50 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx0 := hN0.trans_le hNx
  have he0 : 0 ≤ ν - τ := by have hh := typeII_nu_lower hblock hν0; norm_num [τ] at *; linarith
  have he1 : (1 + 2 / (10 : ℝ) ^ 18) * (ν - τ) ≤ 13 / 50 := by
    norm_num [τ, Payment.dyadicSlack] at hν1 ⊢
    linarith
  calc
    _ ≤ x ^ (ν - τ) := hS
    _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (ν - τ) := Real.rpow_le_rpow hx0.le hxN he0
    _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (ν - τ)) := (Real.rpow_mul hN0.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 he1

theorem two_shortScale_le_mobius_level {N x ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) {θ ξ : ℝ} (hblock : Block θ ξ)
    (hν0 : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (c : ℕ)
    (hS : wfShortScale c ≤ x ^ (ν - τ)) : 2 * 2 ^ c ≤ ⌊N ^ (3 / 5 : ℝ)⌋₊ := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h2 : (2 : ℝ) ≤ N ^ (1 / 100 : ℝ) :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hcoarse := wfShortScale_coarse_bound hN hNx hxN hblock hν0 hν1 c hS
  apply Nat.le_floor
  calc
    ((2 * 2 ^ c : ℕ) : ℝ) = 2 * wfShortScale c := by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, wfShortScale]
    _ ≤ N ^ (1 / 100 : ℝ) * N ^ (13 / 50 : ℝ) :=
      mul_le_mul h2 hcoarse (wfShortScale_pos c).le (Real.rpow_nonneg hN0.le _)
    _ = N ^ (27 / 100 : ℝ) := by rw [← Real.rpow_add hN0]; congr 1; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

theorem full_short_carrier_subset_mobius_level {N x ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) {θ ξ : ℝ} (hblock : Block θ ξ)
    (hν0 : 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν)
    (hν1 : ν ≤ 1 / 4 + Payment.dyadicSlack) (c : ℕ)
    (hS : wfShortScale c ≤ x ^ (ν - τ)) :
    Ico (2 ^ c) (2 * 2 ^ c) ⊆ Icc 1 ⌊N ^ (3 / 5 : ℝ)⌋₊ := by
  intro s hs
  have hbound := two_shortScale_le_mobius_level hN hNx hxN hblock hν0 hν1 c hS
  have htwo := Nat.one_le_two_pow (n := c)
  have hh := mem_Ico.mp hs
  exact mem_Icc.mpr ⟨htwo.trans hh.1, hh.2.le.trans hbound⟩

theorem mobius_level_le_N {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (⌊N ^ (3 / 5 : ℝ)⌋₊ : ℝ) ≤ N := by
  apply (Nat.floor_le (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)).trans
  exact (Real.rpow_le_rpow_of_exponent_le
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one N)

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
