import Erdos287.ClassicalDI.Dispersion.GammaFactored.HBSupport
import Erdos287.ClassicalDI.TypeI.Geometry.Shells

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

 theorem thousand_le_slack_power {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (1024 : ℝ) ≤ x ^ Payment.dyadicSlack := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  apply ((by norm_num : (1024 : ℝ) ≤ 10 ^ (256 : ℕ)).trans
    (fixed_plane_derivative_constant_M26 (Threshold.legacy_quarter_le hx))).trans
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [DITail.omega, Payment.dyadicSlack])

 theorem free_scale_bounds {x m D : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hDlo : x / 1024 ≤ x ^ m * D) (hDhi : x ^ m * D ≤ 256 * x) :
    x ^ (1 - m - Payment.dyadicSlack) ≤ D ∧ D ≤ x ^ (1 - m + Payment.dyadicSlack) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hconst := thousand_le_slack_power hx
  have hxm : 0 < x ^ m := Real.rpow_pos_of_pos hx0 _
  have hsmall : x ^ (1 - Payment.dyadicSlack) ≤ x / 1024 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)).mpr
    calc
      _ ≤ x ^ (1 - Payment.dyadicSlack) * x ^ Payment.dyadicSlack :=
        mul_le_mul_of_nonneg_left hconst (Real.rpow_nonneg hx0.le _)
      _ = x := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hlarge : 256 * x ≤ x ^ (1 + Payment.dyadicSlack) := by
    calc
      _ ≤ x ^ Payment.dyadicSlack * x := mul_le_mul_of_nonneg_right ((by norm_num : (256 : ℝ) ≤ 1024).trans hconst) hx0.le
      _ = _ := by rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
  constructor
  · apply (mul_le_mul_iff_right₀ hxm).mp
    calc
      x ^ m * x ^ (1 - m - Payment.dyadicSlack) = x ^ (1 - Payment.dyadicSlack) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := hsmall.trans hDlo
  · apply (mul_le_mul_iff_right₀ hxm).mp
    calc
      _ ≤ x ^ (1 + Payment.dyadicSlack) := hDhi.trans hlarge
      _ = _ := by symm; rw [← Real.rpow_add hx0]; congr 1; ring

 theorem short_scale_bounds {x ξ ρ d C : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hd1 : 1 ≤ d) (hd : d ≤ x ^ typeISmoothingExponent)
    (hC0 : 0 ≤ C) (hqlo : x ^ ξ ≤ 4 * d * x ^ ρ * C)
    (hqhi : d * x ^ ρ * C ≤ 2 * x ^ ξ) :
    x ^ (ξ - ρ - Payment.dyadicSlack) ≤ C ∧ C ≤ x ^ (ξ - ρ + Payment.dyadicSlack) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hxρ : 0 < x ^ ρ := Real.rpow_pos_of_pos hx0 _
  have hslack := TypeI.four_le_halfSlack_power hx
  have h4d : 4 * d ≤ x ^ Payment.dyadicSlack := by
    calc
      _ ≤ x ^ (Payment.dyadicSlack / 2) * x ^ typeISmoothingExponent :=
        mul_le_mul hslack hd (by linarith) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (Payment.dyadicSlack / 2 + typeISmoothingExponent) := (Real.rpow_add hx0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [typeISmoothingExponent, Payment.dyadicSlack])
  have h2 : (2 : ℝ) ≤ x ^ Payment.dyadicSlack := (by norm_num : (2 : ℝ) ≤ 1024).trans (thousand_le_slack_power hx)
  constructor
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx0 Payment.dyadicSlack)).mp
    calc
      x ^ Payment.dyadicSlack * x ^ (ξ - ρ - Payment.dyadicSlack) = x ^ (ξ - ρ) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ 4 * d * C := by
        apply (mul_le_mul_iff_right₀ hxρ).mp
        convert hqlo using 1
        · rw [← Real.rpow_add hx0]; congr 1; ring
        · ring
      _ ≤ x ^ Payment.dyadicSlack * C := mul_le_mul_of_nonneg_right h4d hC0
  · apply (mul_le_mul_iff_right₀ hxρ).mp
    calc
      x ^ ρ * C ≤ d * x ^ ρ * C := by
        have hh := le_mul_of_one_le_left (mul_nonneg hxρ.le hC0) hd1
        convert hh using 1 <;> ring
      _ ≤ 2 * x ^ ξ := hqhi
      _ ≤ x ^ Payment.dyadicSlack * x ^ ξ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        rw [← Real.rpow_add hx0]
        symm
        rw [← Real.rpow_add hx0]
        congr 1
        ring

 theorem short_scale_of_product_support {x ξ ρ : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (d R₀ C r c q : ℕ) (hd0 : 0 < d) (hd : (d : ℝ) ≤ x ^ typeISmoothingExponent)
    (hr : R₀ ≤ r ∧ r ≤ 2 * R₀) (hc : C ≤ c ∧ c ≤ 2 * C)
    (hR : ((d * R₀ : ℕ) : ℝ) = x ^ ρ)
    (hprod : q = (d * r) * (d * c)) (hq : x ^ ξ ≤ q ∧ (q : ℝ) ≤ 2 * x ^ ξ) :
    x ^ (ξ - ρ - Payment.dyadicSlack) ≤ C ∧
      (C : ℝ) ≤ x ^ (ξ - ρ + Payment.dyadicSlack) := by
  have hqlo : x ^ ξ ≤ 4 * (d : ℝ) * x ^ ρ * C := by
    apply hq.1.trans
    calc
      (q : ℝ) = ((d : ℝ) * r) * ((d : ℝ) * c) := by rw [hprod]; push_cast; ring
      _ ≤ ((d : ℝ) * (2 * R₀)) * ((d : ℝ) * (2 * C)) := by
        gcongr
        · exact_mod_cast hr.2
        · exact_mod_cast hc.2
      _ = 4 * (d : ℝ) * x ^ ρ * C := by rw [← hR]; push_cast; ring
  have hqhi : (d : ℝ) * x ^ ρ * C ≤ 2 * x ^ ξ := by
    apply le_trans _ hq.2
    calc
      (d : ℝ) * x ^ ρ * C = ((d : ℝ) * R₀) * ((d : ℝ) * C) := by rw [← hR]; push_cast; ring
      _ ≤ ((d : ℝ) * r) * ((d : ℝ) * c) := by
        gcongr
        · exact_mod_cast hr.1
        · exact_mod_cast hc.1
      _ = q := by rw [hprod]; push_cast; ring
  exact short_scale_bounds hx (by exact_mod_cast hd0) hd (Nat.cast_nonneg _) hqlo hqhi

 def scaleExponent (x R : ℝ) : ℝ := Real.log R / Real.log x

 theorem rpow_scaleExponent {x R : ℝ} (hx : 1 < x) (hR : 0 < R) :
    x ^ scaleExponent x R = R := by
  rw [scaleExponent, Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm (Real.log x),
    div_mul_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hR]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
