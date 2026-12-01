import Erdos287.ClassicalDI.Dispersion.GammaFactored.SplitData
import Erdos287.ClassicalDI.Dispersion.GammaFactored.PhysicalLengths

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

 theorem typeI_region_of_source_support {x θ ξ ρ : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : Block θ ξ)
    (w : ArithmeticFunction ℂ) (f : SplitData x (σ θ ξ - 3 * θ - τ) w)
    {r c : ℕ} (hr : f.long r ≠ 0) (hc : f.short c ≠ 0)
    (hRlo : x ^ ρ ≤ r) (hRhi : (r : ℝ) ≤ 2 * x ^ ρ) (hq : x ^ ξ ≤ (r : ℝ) * c)
    {block j : ℕ} (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI (σ θ ξ) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block) :
    Payment.TypeIRegion θ ξ ρ
      (scaleExponent x (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box))) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hf := factor_scale_exponent_bounds hx hRlo hRhi (Nat.cast_nonneg r) (Nat.cast_nonneg c)
    hq (f.short_support c hc) (f.long_support r hr)
  obtain ⟨i, hsel, hi, hscale⟩ := hb_typeI_outer_selection box hI
  have hM : (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box) : ℝ) = (2 : ℝ) ^ box i := by
    simp only [boxSelectedLower, hsel, prod_singleton, Nat.cast_pow, Nat.cast_ofNat]
  have hm : σ θ ξ ≤ scaleExponent x (boxSelectedLower box (hbBoxOuterSelection (σ θ ξ) block j box)) := by
    rw [scaleExponent, hM]
    simpa only [boxFactorExponent, hxblock, Real.log_pow, Nat.cast_ofNat] using hscale
  exact ⟨h, (sub_le_self _ (by norm_num [Payment.dyadicSlack])).trans hm, hf.1, hf.2.trans (by linarith only [show (0 : ℝ) ≤ Payment.dyadicSlack by norm_num [Payment.dyadicSlack]])⟩

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
