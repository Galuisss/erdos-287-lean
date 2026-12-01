import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Erdos287.ClassicalDI.Payment

noncomputable section

/-- The original determinant diagonal and the two classical spectral sizes. -/
def typeIISource (Q R V K H : ℝ) : ℝ :=
  K * Q ^ 2 * R ^ 2 * V ^ 2 * H +
    Q * R * V ^ 3 * Real.sqrt V * H +
    Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H

def typeIIPrefactor (Q R S M K x : ℝ) : ℝ := Q ^ 2 * K * M * x / (R ^ 2 * S ^ 2)

def typeIIModel (Q R S V M K x H : ℝ) : ℝ :=
  typeIIPrefactor Q R S M K x * typeIISource Q R V K H

/-- The normalized square before choosing either height. -/
theorem typeII_normalized_height {Q R S V M K x H : ℝ}
    (hR : R ≠ 0) (hS : S ≠ 0) (hV : V ≠ 0) (hx : x ≠ 0)
    (hMV : M * V = x) (hK : K = V / S) :
    typeIIModel Q R S V M K x H / (x * V / S) ^ 2 =
      H * (Q ^ 4 * K ^ 2 / V + Q ^ 3 * K * Real.sqrt V / R +
        Q ^ 2 * Q ^ (1 / 4 : ℝ) * K * Real.sqrt R / R) := by
  have hM : M = x / V := (eq_div_iff hV).mpr hMV
  rw [typeIIModel, typeIIPrefactor, typeIISource, hM, hK]
  field_simp
  <;> ring

def typeIISixSquares (Q R S V K x : ℝ) : ℝ :=
  Q ^ 6 * R ^ 2 * V ^ 2 / (S * x) +
    Q ^ 5 * R * V ^ 2 * Real.sqrt V / x +
    Q ^ 4 * Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 2 / x +
    Q ^ 6 * K ^ 2 / V +
    Q ^ 5 * K * Real.sqrt V / R +
    Q ^ 4 * Q ^ (1 / 4 : ℝ) * K * Real.sqrt R / R

theorem typeII_normalized_square {Q R S V M K x H A c z : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) (hV : 0 < V) (hM : 0 < M) (hx : 0 < x)
    (hMV : M * V = x) (hK : K = V / S)
    (hH : H ≤ c * (Q ^ 2 * R ^ 2 * S / M + Q ^ 2))
    (hfirst : z ^ 2 ≤ A ^ 2 * typeIIModel Q R S V M K x H) :
    (z / (x * V / S)) ^ 2 ≤ A ^ 2 * c * typeIISixSquares Q R S V K x := by
  have hcoeff : 0 ≤ Q ^ 4 * K ^ 2 / V + Q ^ 3 * K * Real.sqrt V / R +
      Q ^ 2 * Q ^ (1 / 4 : ℝ) * K * Real.sqrt R / R := by
    rw [hK]
    positivity
  have hM' : M = x / V := (eq_div_iff hV.ne').mpr hMV
  calc
    _ ≤ (A ^ 2 * typeIIModel Q R S V M K x H) / (x * V / S) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hfirst (by positivity)
    _ = A ^ 2 * (H * (Q ^ 4 * K ^ 2 / V + Q ^ 3 * K * Real.sqrt V / R +
        Q ^ 2 * Q ^ (1 / 4 : ℝ) * K * Real.sqrt R / R)) := by
      rw [mul_div_assoc, typeII_normalized_height hR.ne' hS.ne' hV.ne' hx.ne' hMV hK]
    _ ≤ A ^ 2 * ((c * (Q ^ 2 * R ^ 2 * S / M + Q ^ 2)) *
        (Q ^ 4 * K ^ 2 / V + Q ^ 3 * K * Real.sqrt V / R +
          Q ^ 2 * Q ^ (1 / 4 : ℝ) * K * Real.sqrt R / R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH hcoeff) (sq_nonneg A)
    _ = _ := by
      rw [typeIISixSquares, hM', hK]
      field_simp
      <;> ring

/-- The corrected Poisson zero term fits in the first classical spectral size. -/
theorem typeII_corrected_term_le {Q R V W : ℝ}
    (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V) (hW : W ≤ Q ^ 2 * V ^ 2) :
    R ^ 2 * W * (Q * V ^ 2) ≤ Q ^ 4 * R ^ 2 * V ^ 5 := by
  have hq : 0 ≤ Q := zero_le_one.trans hQ
  have hv : 0 ≤ V := zero_le_one.trans hV
  calc
    _ ≤ R ^ 2 * (Q ^ 2 * V ^ 2) * (Q * V ^ 2) := by gcongr
    _ = Q ^ 3 * R ^ 2 * V ^ 4 := by ring
    _ ≤ Q ^ 4 * R ^ 2 * V ^ 5 := by
      have he : 1 ≤ Q * V := one_le_mul_of_one_le_of_one_le hQ hV
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ Q ^ 3 * R ^ 2 * V ^ 4 by positivity)
      nlinarith only [hh]

end

end Erdos287.ClassicalDI.Payment
