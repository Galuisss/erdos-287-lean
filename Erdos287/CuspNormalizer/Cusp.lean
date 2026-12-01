module

public import Erdos287.CuspNormalizer.Geometry
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups OnePoint

/-- On the actual projective boundary the prescribed matrix sends infinity to `1 / v`. -/
theorem cuspDataOfBezout_smul_infty (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (b d : ℤ) (hbezout : (u : ℤ) * d - (v : ℤ) * b = 1) :
    Matrix.SpecialLinearGroup.mapGL ℝ ((cuspDataOfBezout u v b d hbezout).element hu) •
        (∞ : OnePoint ℝ) = ((1 / (v : ℝ) : ℝ) : OnePoint ℝ) := by
  have h00 : Matrix.SpecialLinearGroup.mapGL ℝ
      ((cuspDataOfBezout u v b d hbezout).element hu) 0 0 =
      (Real.sqrt (u : ℝ))⁻¹ * u := by
    change ((cuspDataOfBezout u v b d hbezout).matrix) 0 0 = _
    rw [matrix_cuspDataOfBezout]
    simp
  have h10 : Matrix.SpecialLinearGroup.mapGL ℝ
      ((cuspDataOfBezout u v b d hbezout).element hu) 1 0 =
      (Real.sqrt (u : ℝ))⁻¹ * ((u : ℝ) * v) := by
    change ((cuspDataOfBezout u v b d hbezout).matrix) 1 0 = _
    rw [matrix_cuspDataOfBezout]
    simp
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hu
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hv
  have hs : Real.sqrt (u : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hu)
  have hn : (Real.sqrt (u : ℝ))⁻¹ * ((u : ℝ) * v) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hs) (mul_ne_zero huR hvR)
  rw [OnePoint.smul_infty_eq_ite, h10, ite_eq_right hn, h00]
  congr 1
  field_simp

end Erdos287.CuspNormalizer
