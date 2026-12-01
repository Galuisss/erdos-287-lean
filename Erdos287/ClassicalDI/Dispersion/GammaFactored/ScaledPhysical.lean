import Erdos287.ClassicalDI.Dispersion.GammaFactored.PhysicalData
import Erdos287.ClassicalDI.Dispersion.GammaFactored.Region

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

 theorem scaled_constant_le_slack_power {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (2048 : ℝ) ≤ x ^ Payment.dyadicSlack := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  apply ((by norm_num : (2048 : ℝ) ≤ 10 ^ (256 : ℕ)).trans
    (fixed_plane_derivative_constant_M26 (Threshold.legacy_quarter_le hx))).trans
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [DITail.omega, Payment.dyadicSlack])

 theorem scaled_free_scale_bounds {x m D : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hDlo : x / 2048 ≤ x ^ m * D) (hDhi : x ^ m * D ≤ 256 * x) :
    x ^ (1 - m - Payment.dyadicSlack) ≤ D ∧ D ≤ x ^ (1 - m + Payment.dyadicSlack) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hconst := scaled_constant_le_slack_power hx
  have hxm : 0 < x ^ m := Real.rpow_pos_of_pos hx0 _
  have hsmall : x ^ (1 - Payment.dyadicSlack) ≤ x / 2048 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr
    calc
      _ ≤ x ^ (1 - Payment.dyadicSlack) * x ^ Payment.dyadicSlack :=
        mul_le_mul_of_nonneg_left hconst (Real.rpow_nonneg hx0.le _)
      _ = x := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hlarge : 256 * x ≤ x ^ (1 + Payment.dyadicSlack) := by
    calc
      _ ≤ x ^ Payment.dyadicSlack * x := mul_le_mul_of_nonneg_right ((by norm_num : (256 : ℝ) ≤ 2048).trans hconst) hx0.le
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

 theorem typeI_scaled_long_exponent_lower {x θ ξ M : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hM0 : 0 < M)
    {block j : ℕ} (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI (σ θ ξ) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (hMlo : (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box) : ℝ) / 2 ≤ M) :
    σ θ ξ - Payment.dyadicSlack ≤ scaleExponent x M := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  obtain ⟨i, hsel, hi, hscale⟩ := hb_typeI_outer_selection box hI
  have hscale' : σ θ ξ ≤ boxFactorExponent x box i := by simpa only [hxblock] using hscale
  have hpower : x ^ (σ θ ξ) ≤ boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box) := by
    apply (Real.rpow_le_rpow_of_exponent_le hx1.le hscale').trans_eq
    simpa only [hsel, sum_singleton] using boxSelectedLower_eq_rpow hx1 box (hbBoxOuterSelection (σ θ ξ) block j box)
  have h2 : (2 : ℝ) ≤ x ^ Payment.dyadicSlack :=
    (by norm_num : (2 : ℝ) ≤ 1024).trans (thousand_le_slack_power hx)
  have hp : x ^ (σ θ ξ) ≤ x ^ (Payment.dyadicSlack + scaleExponent x M) := by
    calc
      _ ≤ (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box) : ℝ) := hpower
      _ ≤ 2 * M := by linarith only [hMlo]
      _ ≤ x ^ Payment.dyadicSlack * M := mul_le_mul_of_nonneg_right h2 hM0.le
      _ = _ := by rw [Real.rpow_add hx0, rpow_scaleExponent hx1 hM0]
  have he := (Real.rpow_le_rpow_left_iff hx1).mp hp
  linarith only [he]

 theorem typeI_region_of_scaled_source_support {x θ ξ ρ M : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Block θ ξ) (hM0 : 0 < M)
    (w : ArithmeticFunction ℂ) (f : SplitData x (σ θ ξ - 3 * θ - τ) w)
    {r c : ℕ} (hr : f.long r ≠ 0) (hc : f.short c ≠ 0)
    (hRlo : x ^ ρ ≤ r) (hRhi : (r : ℝ) ≤ 2 * x ^ ρ) (hq : x ^ ξ ≤ (r : ℝ) * c)
    {block j : ℕ} (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI (σ θ ξ) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (hMlo : (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box) : ℝ) / 2 ≤ M) :
    Payment.TypeIRegion θ ξ ρ (scaleExponent x M) := by
  have hf := factor_scale_exponent_bounds hx hRlo hRhi (Nat.cast_nonneg r) (Nat.cast_nonneg c)
    hq (f.short_support c hc) (f.long_support r hr)
  exact ⟨h, typeI_scaled_long_exponent_lower hx hM0 box hI hxblock hMlo, hf.1,
    hf.2.trans (le_add_of_nonneg_right (by norm_num [Payment.dyadicSlack]))⟩
 def fixedScalesOfScaledSupport {x θ ξ ρ m : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (U Wcap : ℝ) (hU1 : 1 < U)
    (hUlo : x ^ (θ - TypeI.scaleSlack) ≤ U) (hUhi : U ≤ x ^ (θ + TypeI.scaleSlack))
    (hWcap : Wcap ≤ x ^ (ρ + max 0 (θ + ξ - m) + TypeI.scaleSlack / 2))
    (d R₀ C r c q : ℕ) (hd0 : 0 < d) (hd : (d : ℝ) ≤ x ^ typeISmoothingExponent)
    (hr : R₀ ≤ r ∧ r ≤ 2 * R₀) (hc : C ≤ c ∧ c ≤ 2 * C)
    (hR : ((d * R₀ : ℕ) : ℝ) = x ^ ρ)
    (hprod : q = (d * r) * (d * c)) (hq : x ^ ξ ≤ q ∧ (q : ℝ) ≤ 2 * x ^ ξ)
    (Prime : Finset ℕ) (σ₀ : ℝ) (block j v bv : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v ≠ 0)
    (hvb : 2 ^ bv ≤ v ∧ v < 2 ^ (bv + 1))
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (hMlo : (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) / 2 ≤ x ^ m)
    (hMhi : x ^ m ≤ boxSelectedLower box (hbBoxOuterSelection σ₀ block j box)) :
    TypeI.FixedScales x θ ξ ρ m := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hs := short_scale_of_product_support hx d R₀ C r c q hd0 hd hr hc hR hprod hq
  have hvb' := hb_right_dyadic_scale_bounds σ₀ hj hj4 box hactive hv hvb
  rw [← hxblock] at hvb'
  have hD0 : 0 ≤ (2 : ℝ) ^ bv := by positivity
  have hlo := mul_le_mul_of_nonneg_right hMlo hD0
  have hhi := mul_le_mul_of_nonneg_right hMhi hD0
  have hprodlo : x / 2048 ≤ x ^ m * (2 : ℝ) ^ bv := by nlinarith only [hvb'.1, hlo]
  have hprodhi : x ^ m * (2 : ℝ) ^ bv ≤ 256 * x := hhi.trans hvb'.2
  have hfree := scaled_free_scale_bounds hx hprodlo hprodhi
  exact {
    U := U
    C := C
    D := (2 : ℝ) ^ bv
    R := (d * R₀ : ℕ)
    Wcap := Wcap
    unit_lower := hU1
    unit_lo := hUlo
    unit_hi := hUhi
    short_lo := hs.1
    short_hi := hs.2
    free_lo := hfree.1
    free_hi := hfree.2
    long_lo := by rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [TypeI.scaleSlack, Payment.dyadicSlack])
    long_hi := by rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [TypeI.scaleSlack, Payment.dyadicSlack])
    determinant_cap := hWcap }

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
