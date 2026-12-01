import Erdos287.ClassicalDI.SharedShort.Physical
import Erdos287.ClassicalDI.SharedShort.DeterminantZero
import Erdos287.ClassicalDI.SharedShort.Cost

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment CorrectedBound
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

namespace FrozenFamilyData
variable {x : ℝ} (f : FrozenFamilyData x)

theorem shell_bound_of_geometry (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {D C R : ℝ} {Ju Jv Jw : ℕ} (hR0 : 0 ≤ R)
    (hgeom : ∀ ju ∈ range (Ju + 1), ∀ jv ∈ range (Jv + 1), ∀ jw ∈ range (Jw + 1),
      ∀ negativeW : Bool,
      f.shell D C (overlapCutoff x) (secondHWindowScale ju) (secondHWindowScale jv)
        (secondHWindowScale jw) negativeW ≠ 0 →
      ∃ s : ShellGeometry x (f.mapped (overlapCutoff x)),
        s.U = secondHWindowScale ju ∧ s.v = secondHWindowScale jv ∧ s.W = secondHWindowScale jw ∧
        s.D = D ∧ s.C = C ∧ s.R = R ∧ s.b ≤ x ^ (4 * IntervalMean.v))
    {ju jv jw : ℕ} (hu : ju ∈ range (Ju + 1)) (hv : jv ∈ range (Jv + 1))
    (hw : jw ∈ range (Jw + 1)) (negativeW : Bool) :
    ‖f.shell D C (overlapCutoff x) (secondHWindowScale ju) (secondHWindowScale jv)
      (secondHWindowScale jw) negativeW‖ ≤
      Threshold.spectralConstant * x ^ (15 * IntervalMean.d + 22 * IntervalMean.v) *
        spectralSource f.coefficients.Q R f.coefficients.V f.coefficients.Y := by
  have hx0 := Threshold.pos_of_quarter_le hx
  by_cases he : f.shell D C (overlapCutoff x) (secondHWindowScale ju) (secondHWindowScale jv)
      (secondHWindowScale jw) negativeW = 0
  · rw [he, norm_zero]
    have hCsp := Threshold.spectralConstant_pos
    unfold spectralSource
    positivity
  · obtain ⟨s, hsU, hsv, hsW, hsD, hsC, hsR, hsb⟩ := hgeom ju hu jv hv jw hw negativeW he
    have hh := s.actual_norm_bound hx negativeW
    rw [hsR] at hh
    have hcost := physical_cost_le hx (zero_le_one.trans s.b_lower) hsb
    have hspect : 0 ≤ spectralSource f.coefficients.Q R f.coefficients.V f.coefficients.Y := by
      have hR : 0 ≤ R := hsR ▸ s.R_nonneg
      unfold spectralSource
      positivity
    have hmul := mul_le_mul_of_nonneg_right hcost hspect
    simpa only [ShellGeometry.source, shell, hsU, hsv, hsW, hsD, hsC, hsR,
      mapped, MappedFamilyData.withClass] using hh.trans hmul

end FrozenFamilyData
end
end Erdos287.ClassicalDI.SharedShort
