import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Exponent
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Geometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem short_exponent_numeric {theta xi nu : ℝ} (hregion : Block theta xi)
    (hnu : 1 - 3 * σ theta xi - Payment.dyadicSlack ≤ nu)
    (hnu' : nu ≤ 1 / 4 + Payment.dyadicSlack) :
    19 / 250 ≤ nu ∧ nu ≤ 13 / 50 := by
  rcases hregion with ⟨htheta0, htheta1, hxi0, hxi1⟩
  dsimp [σ, δ, τ, b, Payment.dyadicSlack] at *
  constructor <;> linarith

/-- The full new exponent region gives the original short dyad a positive 3/40 scale. -/
theorem actual_short_power_scales_M0 {N x nu V v theta xi : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (hregion : Block theta xi)
    (hnu : 1 - 3 * σ theta xi - Payment.dyadicSlack ≤ nu)
    (hnu' : nu ≤ 1 / 4 + Payment.dyadicSlack)
    (hV : 0 ≤ V) (hVv : V ≤ v) (hscale : x ^ nu ≤ 2 * V)
    (hv : v ≤ 256 * x ^ nu) :
    N ^ (3 / 40 : ℝ) ≤ V ∧ v ≤ N ^ (3 / 10 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx1 := hN1.trans hNx
  have hnuBounds := short_exponent_numeric hregion hnu hnu'
  have h100 := Dispersion.hundred_le_omega_power hN
  have hconst : (512 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h100 2
    rw [← Real.rpow_mul_natCast hN0.le] at hp
    exact ((by norm_num : (512 : ℝ) ≤ 100 ^ (2 : ℕ)).trans hp).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := (by norm_num : (2 : ℝ) ≤ 512).trans hconst
  have hlower : 2 * N ^ (3 / 40 : ℝ) ≤ 2 * V := by
    calc
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (3 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN0.le _)
      _ = N ^ (19 / 250 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ N ^ nu := Real.rpow_le_rpow_of_exponent_le hN1 hnuBounds.1
      _ ≤ x ^ nu := Real.rpow_le_rpow hN0.le hNx (by linarith only [hnuBounds.1])
      _ ≤ _ := hscale
  refine ⟨by linarith only [hlower], ?_⟩
  calc
    _ ≤ 256 * x ^ nu := hv
    _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ (1 + 2 * IntervalMean.v)) ^ (13 / 50 : ℝ) := by
      apply mul_le_mul ((by norm_num : (256 : ℝ) ≤ 512).trans hconst)
        ((Real.rpow_le_rpow_of_exponent_le hx1 hnuBounds.2).trans
          (Real.rpow_le_rpow hx0.le hxN (by norm_num))) (Real.rpow_nonneg hx0.le _) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + (1 + 2 * IntervalMean.v) * (13 / 50)) := by
      rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])

theorem hb_typeII_actual_inner_power_bounds_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {Prime : Finset ℕ} {block j b v : ℕ}
    (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hxN : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 * IntervalMean.v))
    {theta xi : ℝ} (hregion : Block theta xi) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes Prime block j) (hII : ¬hbBoxTypeI (σ theta xi) block j box)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection (σ theta xi) block j box) v ≠ 0)
    (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    N ^ (3 / 40 : ℝ) ≤ (2 : ℝ) ^ b ∧ (v : ℝ) ≤ N ^ (3 / 10 : ℝ) := by
  have hnu := shortExponent_typeII_bounds_M0 hregion (hN.trans hNx) hj hj4 box hbox hII
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hscale := shortExponent_dyadic_support hx1 (dyadicHBCutoff block) j b v hj hj4 box _ hv hvb
  have hvhi := (shortExponent_support hx1 (dyadicHBCutoff block) j v hj hj4 box _ hv).2
  exact actual_short_power_scales_M0 hN hNx hxN hregion hnu.1 hnu.2 (by positivity)
    (by exact_mod_cast (mem_Ico.mp hvb).1) hscale.1 hvhi

end
end Erdos287.ClassicalDI.SharedShort.HB
