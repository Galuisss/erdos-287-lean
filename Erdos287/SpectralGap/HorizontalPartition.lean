module

public import Erdos287.SpectralGap.CompactOrbitSeeds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

def horizontalBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

def horizontalWindow (z : UpperHalfPlane) : ℂ := horizontalBump z.re

lemma horizontalWindow_coordinateSmooth : CoordinateSmooth horizontalWindow := by
  have hc : ContDiff ℝ ∞ (fun w : ℂ => (horizontalBump w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (horizontalBump.contDiff.comp Complex.reCLM.contDiff)
  exact CoordinateSmooth.of_complex hc

lemma horizontalWindow_support (z : UpperHalfPlane) (hz : horizontalWindow z ≠ 0) : |z.re| ≤ 2 := by
  have hh : z.re ∈ Function.support horizontalBump := by
    change horizontalBump z.re ≠ 0
    exact Complex.ofReal_ne_zero.mp hz
  rw [horizontalBump.support_eq] at hh
  have ht : |z.re| < 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, horizontalBump] using hh
  exact ht.le

def horizontalDenominator := horizontalPeriodization horizontalWindow

lemma horizontalDenominator_re_ge_one (z : UpperHalfPlane) : 1 ≤ (horizontalDenominator z).re := by
  let k : ℤ := -⌊z.re⌋
  have hx : |(k : ℝ) + z.re| ≤ 1 := by
    have hlow := Int.floor_le z.re
    have hhigh := Int.lt_floor_add_one z.re
    dsimp only [k]
    rw [Int.cast_neg]
    rw [abs_le]
    constructor <;> linarith
  have hterm : (horizontalWindow ((k : ℝ) +ᵥ z)).re = 1 := by
    change horizontalBump (((k : ℝ) +ᵥ z).re) = 1
    apply horizontalBump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, UpperHalfPlane.vadd_re, sub_zero,
      horizontalBump] using hx
  have hs : Summable (fun j : ℤ => horizontalWindow ((j : ℝ) +ᵥ z)) :=
    summable_of_hasFiniteSupport (horizontal_terms_hasFiniteSupport horizontalWindow horizontalWindow_support z)
  have hsum := Complex.hasSum_re hs.hasSum
  have hn := hsum.summable.le_tsum k (fun j _ => by
    change 0 ≤ horizontalBump (((j : ℝ) +ᵥ z).re)
    exact horizontalBump.nonneg)
  rw [hterm, hsum.tsum_eq] at hn
  exact hn

lemma horizontalDenominator_ne_zero (z : UpperHalfPlane) : horizontalDenominator z ≠ 0 := by
  intro hz
  have hh := horizontalDenominator_re_ge_one z
  rw [hz, Complex.zero_re] at hh
  norm_num at hh

/-- An actual smooth horizontal partition whose translates sum to one, with support in a fixed
finite-width strip. -/
def horizontalPartition (z : UpperHalfPlane) : ℂ := horizontalWindow z / horizontalDenominator z

lemma horizontalPartition_coordinateSmooth : CoordinateSmooth horizontalPartition := by
  intro z
  have hS := horizontalPeriodization_coordinateSmooth horizontalWindow_coordinateSmooth horizontalWindow_support z
  have hn : horizontalDenominator (UpperHalfPlane.ofComplex (z : ℂ)) ≠ 0 := by
    simpa only [UpperHalfPlane.ofComplex_apply] using horizontalDenominator_ne_zero z
  change ContDiffAt ℝ ∞ (fun w => horizontalWindow (UpperHalfPlane.ofComplex w) /
    horizontalDenominator (UpperHalfPlane.ofComplex w)) (z : ℂ)
  simpa only [div_eq_mul_inv, Pi.inv_apply] using!
    (horizontalWindow_coordinateSmooth z).mul (hS.inv hn)

lemma horizontalPartition_support (z : UpperHalfPlane) (hz : horizontalPartition z ≠ 0) : |z.re| ≤ 2 := by
  apply horizontalWindow_support z
  intro hw
  apply hz
  simp only [horizontalPartition, hw, zero_div]

theorem horizontalPartition_sum (z : UpperHalfPlane) :
    (∑' k : ℤ, horizontalPartition ((k : ℝ) +ᵥ z)) = 1 := by
  have hper (k : ℤ) : horizontalDenominator ((k : ℝ) +ᵥ z) = horizontalDenominator z :=
    horizontalPeriodization_translate horizontalWindow k z
  simp_rw [horizontalPartition, hper]
  rw [tsum_div_const]
  exact div_self (horizontalDenominator_ne_zero z)

end

end Erdos287.SpectralGap
