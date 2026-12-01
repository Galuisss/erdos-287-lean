import Erdos287.ClassicalDI.SieveModel.RhoFamily
import Erdos287.ClassicalDI.Dispersion.GammaGeometry

namespace Erdos287.ClassicalDI.FactorableUpper

noncomputable section

open Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem classical_split {N x s : ℝ} {j : ℕ} (f : ArithmeticFunction ℂ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3)
    (hf : DivisorWellFactorable j (N ^ (bs + 4 * δ ^ 2)) f) :
    ∃ r short : ArithmeticFunction ℂ, f = r * short ∧
      (∀ n, r n ≠ 0 → (n : ℝ) ≤ x ^ (b - s)) ∧
      (∀ n, short n ≠ 0 → (n : ℝ) ≤ x ^ s) ∧
      (∀ n, ‖r n‖ ≤ (n.divisors.card : ℝ) ^ j) ∧
      (∀ n, ‖short n‖ ≤ (n.divisors.card : ℝ) ^ j) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx0 := hN0.trans_le hNx
  have hx1 := hN1.trans hNx
  let D := N ^ (bs + 4 * δ ^ 2)
  let S := x ^ s
  have hS0 : 0 < S := Real.rpow_pos_of_pos hx0 _
  have hS1 : 1 ≤ S := Real.one_le_rpow hx1 hs0
  have hSD : S ≤ D := by
    dsimp [S, D]
    calc
      _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ s := Real.rpow_le_rpow hx0.le hxN hs0
      _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * s) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [bs, δ] at *; linarith)
  have hDupper : D ≤ x ^ b := by
    calc
      _ ≤ x ^ (bs + 4 * δ ^ 2) := Real.rpow_le_rpow hN0.le hNx (by positivity)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [bs, b, δ])
  have hR1 : 1 ≤ D / S := (le_div_iff₀ hS0).mpr (by simpa using hSD)
  have hRS : D / S * S = D := div_mul_cancel₀ _ hS0.ne'
  obtain ⟨r, short, heq, hr, hs, hnr, hns⟩ := hf (D / S) S hR1 hS1 hRS
  refine ⟨r, short, heq, ?_, hs, hnr, hns⟩
  intro n hn
  apply (hr n hn).trans
  dsimp [S]
  rw [Real.rpow_sub hx0]
  exact div_le_div_of_nonneg_right hDupper (Real.rpow_nonneg hx0.le s)

theorem factor_dyadic_exponent_bounds {N x s : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (R Q : Finset ℕ) {r q short rBlock mainBlock : ℕ}
    (hr : r ∈ dyadicSlice R rBlock) (hq : q ∈ dyadicSlice Q mainBlock)
    (hr0 : 0 < r) (hq0 : 0 < q) (hprod : r * short = q)
    (hrupper : (r : ℝ) ≤ x ^ (b - s)) (hshort : (short : ℝ) ≤ x ^ s)
    (hs : s ≤ 1 / 3) :
    dyadicLabelExponent x mainBlock - s - Payment.dyadicSlack ≤ dyadicLabelExponent x rBlock ∧
      dyadicLabelExponent x rBlock ≤ b - s := by
  have hx := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hrb := dyadicSlice_power_bounds hx R hr hr0
  have hqb := dyadicSlice_power_bounds hx Q hq hq0
  have htwo : (2 : ℝ) ≤ x ^ Payment.dyadicSlack :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power (hN.trans hNx))).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [Payment.dyadicSlack]))
  have hpow : x ^ dyadicLabelExponent x mainBlock ≤
      x ^ (Payment.dyadicSlack + dyadicLabelExponent x rBlock + s) := by
    calc
      _ ≤ (r : ℝ) * short := by simpa only [← hprod, Nat.cast_mul] using hqb.1
      _ ≤ (2 * x ^ dyadicLabelExponent x rBlock) * x ^ s :=
        mul_le_mul hrb.2.le hshort (Nat.cast_nonneg _) (by positivity)
      _ ≤ (x ^ Payment.dyadicSlack * x ^ dyadicLabelExponent x rBlock) * x ^ s := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
  have hlo := (Real.rpow_le_rpow_left_iff hx).mp hpow
  refine ⟨by linarith only [hlo], ?_⟩
  exact dyadicLabelExponent_le hx0.le hx le_rfl (by norm_num [b] at *; linarith) R hr hr0 hrupper

end
end Erdos287.ClassicalDI.FactorableUpper
