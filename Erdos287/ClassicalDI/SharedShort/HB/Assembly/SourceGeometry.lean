import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.WFGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem short_separation_from_ideal {N x theta xi nu rho S V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hV : 0 ≤ V)
    (hregion : Payment.TypeIIRegion theta xi nu rho)
    (hS : S = x ^ (xi - rho)) (hscale : x ^ nu ≤ 2 * V) :
    S ≤ V * N ^ (-(1 / 20000000000 : ℝ)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx1 := hN1.trans hNx
  have hSbudget : S ≤ x ^ (nu - τ + Payment.dyadicSlack) := by
    rw [hS]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hregion.rho_lower])
  have hdec : x ^ (-(τ - Payment.dyadicSlack)) ≤ N ^ (-(τ - Payment.dyadicSlack)) :=
    Real.rpow_le_rpow_of_nonpos hN0 hNx (by norm_num [τ, Payment.dyadicSlack])
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)
  have hsmall : 2 * N ^ (-(τ - Payment.dyadicSlack)) ≤ N ^ (-(1 / 20000000000 : ℝ)) := by
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (-(τ - Payment.dyadicSlack)) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _)
      _ = N ^ (1 / (10 : ℝ) ^ 18 - (τ - Payment.dyadicSlack)) := by rw [← Real.rpow_add hN0]; congr 1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [τ, Payment.dyadicSlack])
  calc
    _ ≤ x ^ (nu - τ + Payment.dyadicSlack) := hSbudget
    _ = x ^ nu * x ^ (-(τ - Payment.dyadicSlack)) := by rw [← Real.rpow_add hx0]; congr 1; ring
    _ ≤ (2 * V) * N ^ (-(τ - Payment.dyadicSlack)) :=
      mul_le_mul hscale hdec (Real.rpow_nonneg hx0.le _) (by positivity)
    _ = V * (2 * N ^ (-(τ - Payment.dyadicSlack))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hV

theorem two_short_scale_le_level_of_ideal {N x theta xi nu rho : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (hregion : Payment.TypeIIRegion theta xi nu rho) (c : ℕ)
    (hS : (2 : ℝ) ^ c = x ^ (xi - rho)) :
    2 * 2 ^ c ≤ ⌊N ^ (3 / 5 : ℝ)⌋₊ := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx1 := hN1.trans hNx
  have hE : xi - rho ≤ 3 / 10 := by
    have hnu := hregion.nu_upper
    have hrho := hregion.rho_lower
    norm_num [τ, Payment.dyadicSlack] at hnu hrho ⊢
    linarith only [hnu, hrho]
  have hcoarse : (2 : ℝ) ^ c ≤ N ^ (31 / 100 : ℝ) := by
    calc
      _ = x ^ (xi - rho) := hS
      _ ≤ x ^ (3 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ (N ^ (1 + 2 * IntervalMean.v)) ^ (3 / 10 : ℝ) := Real.rpow_le_rpow hx0.le hxN (by norm_num)
      _ = N ^ ((1 + 2 * IntervalMean.v) * (3 / 10 : ℝ)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])
  have h2 : (2 : ℝ) ≤ N ^ (1 / 100 : ℝ) :=
    ((by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  apply Nat.le_floor
  calc
    ((2 * 2 ^ c : ℕ) : ℝ) = 2 * (2 : ℝ) ^ c := by push_cast; rfl
    _ ≤ N ^ (1 / 100 : ℝ) * N ^ (31 / 100 : ℝ) := mul_le_mul h2 hcoarse (by positivity) (by positivity)
    _ = N ^ (8 / 25 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

end
end Erdos287.ClassicalDI.SharedShort.HB
