import Erdos287.ClassicalDI.SharedShort.ContextScales
import Erdos287.ClassicalDI.SharedShort.NativeScales.LabelCounts
import Erdos287.ClassicalDI.SharedShort.NativeScales.Rows
import Erdos287.ClassicalDI.SharedShort.NativeScales.Profile

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {a m S V H Y : ℕ} {β : ℕ → ℂ}
  (g : Context A e N x M Aux WF hN a m S V H Y β)
  {θ ξ ν ρ : ℝ} (s : ContextScales g θ ξ ν ρ)
  (d : ℕ) (hd : d ∈ Icc 1 (gcdBound x)) (dL ell : ℕ+)
  (hdL : (dL : ℕ) ∈ d.divisors) (hell : (ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x))
  (negative : Bool)
local notation "D" => g.supportData d hd dL ell hdL hell negative
include s

 theorem cell_pair_cap (cp tj : ℕ) :
    ((((D).cell cp tj).Ps).card : ℝ) ≤ x ^ (20 * IntervalMean.v) * (x ^ θ) ^ 2 * (x ^ ρ) ^ 2 := by
  have hh : ((((D).cell cp tj).Ps).card : ℝ) ≤
      ((cutoffLabelPairs (A := A) (e := e) (Aux := Aux) (WF := WF) hN a m S x ell).card : ℝ) := by
    exact_mod_cast card_filter_le _ _
  have hq : (2 : ℝ) ^ a = x ^ θ := by exact_mod_cast s.aux_power
  have hc := hh.trans (cutoff_pair_card hN a m S ell g.S_pos)
  rw [hq, s.main_quotient_power] at hc
  apply hc.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (fixed_constant_le_b g.hx (by norm_num : (4 : ℝ) ≤ 10 ^ (200 : ℕ)))
      (sq_nonneg _)) (sq_nonneg _)

 theorem cell_V_cap (cp tj : ℕ) :
    (((D).cell cp tj).V : ℝ) ≤ x ^ (20 * IntervalMean.v) * x ^ ν := by
  have hx0 := Threshold.pos_of_quarter_le g.hx
  have hh : (((D).cell cp tj).V : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast sharedCommonReducedScale_le V d (mem_Icc.mp hd).1
  exact (hh.trans s.raw_short_upper).trans (mul_le_mul_of_nonneg_right
    (fixed_constant_le_b g.hx (by norm_num : (256 : ℝ) ≤ 10 ^ (200 : ℕ))) (by positivity))

 theorem cell_m_card (cp tj : ℕ) :
    ((((D).cell cp tj).Ms).card : ℝ) ≤ x ^ (20 * IntervalMean.v) * x ^ ν := by
  have hh : ((((D).cell cp tj).Ms).card : ℝ) ≤ sharedCommonReducedScale V d := by
    exact_mod_cast reducedRows_card V d (mem_Icc.mp hd).1
  exact hh.trans (cell_V_cap g s d hd dL ell hdL hell negative cp tj)

 theorem cell_K_cap (cp tj : ℕ) :
    (((D).cell cp tj).Kt : ℝ) ≤ x ^ (20 * IntervalMean.v) * (x ^ ν / x ^ (ξ - ρ)) := by
  have hx0 := Threshold.pos_of_quarter_le g.hx
  have hh : (((D).cell cp tj).Kt : ℝ) ≤ (V : ℝ) / S :=
    reducedScale_div_le V d S (mem_Icc.mp hd).1
  have hbase : (V : ℝ) / S ≤ 256 * (x ^ ν / x ^ (ξ - ρ)) := by
    rw [← s.short_power]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right s.raw_short_upper (Nat.cast_nonneg S)
  exact (hh.trans hbase).trans (mul_le_mul_of_nonneg_right
    (fixed_constant_le_b g.hx (by norm_num : (256 : ℝ) ≤ 10 ^ (200 : ℕ))) (by positivity))

 theorem cell_t_card (cp tj : ℕ) :
    ((((D).cell cp tj).Ts).card : ℝ) ≤ x ^ (20 * IntervalMean.v) * (x ^ ν / x ^ (ξ - ρ)) := by
  have hh : ((((D).cell cp tj).Ts).card : ℝ) ≤ ((sharedCommonReducedScale V d / S : ℕ) : ℝ) := by
    have hf : (((D).cell cp tj).Ts).card ≤ (gapRows V d S).card := card_filter_le _ _
    exact_mod_cast hf.trans (gapRows_card V d S)
  exact hh.trans (cell_K_cap g s d hd dL ell hdL hell negative cp tj)

 theorem cell_period_cap (cp tj : ℕ) :
    ((D).cell cp tj).Jmax ≤ x ^ (20 * IntervalMean.v) * nativeFixedModulus A e * (x ^ θ) ^ 2 := by
  have hx0 := Threshold.pos_of_quarter_le g.hx
  have hq : (2 : ℝ) ^ a = x ^ θ := by exact_mod_cast s.aux_power
  change expandedCap A e x a ≤ _
  unfold expandedCap nativeFixedModulus
  rw [hq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (x_one_le g.hx)
      (by norm_num [IntervalMean.v])) (Nat.cast_nonneg _)) (sq_nonneg _)

 theorem cell_U_cap (cp tj : ℕ) (hc : cp ∈ (D).Ps.image (D).periodIndex) :
    ((D).cell cp tj).U ≤ x ^ (20 * IntervalMean.v) * (x / x ^ ν) /
      (nativeFixedModulus A e * (x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ)) := by
  obtain ⟨p, hp, hcp⟩ := mem_image.mp hc
  have hp' : p ∈ cutoffLabelPairs hN a m S x ell := hp
  have hs := (mem_filter.mp (mem_filter.mp hp').1).2
  have hg := cutoffLabelPairs_overlap g.hx hN a m S ell p hp'
  have hI : 0 < x / x ^ ν := div_pos (Threshold.pos_of_quarter_le g.hx)
    (Real.rpow_pos_of_pos (Threshold.pos_of_quarter_le g.hx) ν)
  have hM := long_le_twice_ideal g.M_pos.le (Real.rpow_pos_of_pos (Threshold.pos_of_quarter_le g.hx) ν)
    s.product_upper s.ideal_short_upper
  have hu := profile_upper_cap_M0 g.hx g.template_bound hN a m S g.S_pos
    g.M_pos.le hI hM p.1 p.2 hs.1 hs.2 hg cp hcp
  have hq : (2 : ℝ) ^ a = x ^ θ := by exact_mod_cast s.aux_power
  rw [hq, s.main_quotient_power, s.short_power] at hu
  change 6 * M / ((2 : ℝ) ^ cp * S) ≤ _
  rw [s.short_power]
  exact hu

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
