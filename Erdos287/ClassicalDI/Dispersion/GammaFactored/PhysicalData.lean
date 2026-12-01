import Erdos287.ClassicalDI.Dispersion.GammaFactored.PhysicalLengths

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

 def fixedScalesOfSupport {x θ ξ ρ m : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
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
    (hM : (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) = x ^ m) :
    TypeI.FixedScales x θ ξ ρ m := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hs := short_scale_of_product_support hx d R₀ C r c q hd0 hd hr hc hR hprod hq
  have hvb' := hb_right_dyadic_scale_bounds σ₀ hj hj4 box hactive hv hvb
  rw [hM, ← hxblock] at hvb'
  have hfree := free_scale_bounds hx hvb'.1 hvb'.2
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
