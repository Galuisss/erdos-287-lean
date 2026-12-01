import Erdos287.ClassicalDI.Template145.Construction
import Erdos287.Geometry
import Erdos287.Intervals

namespace Erdos287.ClassicalDI.Template145

/-- The numerical window used for the consecutive omitted denominators. -/
theorem edge_window_of_scaled_bounds {S M d x a b z : ℝ}
    (hS : 0 < S) (hM : 100000 ≤ M)
    (hdlower : (389999 / 10000 : ℝ) * S ≤ d)
    (hdupper : d ≤ (1060001 / 10000 : ℝ) * S)
    (hxlower : (38997 / 1000 : ℝ) * S * M ≤ x)
    (hxupper : x ≤ (38999 / 1000 : ℝ) * S * M)
    (ha : 0 ≤ a) (hb : b ≤ (9 / 10000 : ℝ) * S * M)
    (hz : d * z = x + a) (hz1 : d * (z + 1) = x + b) :
    M / Real.exp 1 + 1 < z ∧ z + 1 ≤ M := by
  have hMpos : 0 < M := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hdlower
  have hzprod : 0 < d * z := by
    have : 0 < (38997 / 1000 : ℝ) * S * M := by positivity
    linarith
  have hzpos : 0 < z := (mul_pos_iff_of_pos_left hd).mp hzprod
  have hxz : (38997 / 1000 : ℝ) * M ≤ (1060001 / 10000 : ℝ) * z := by
    apply le_of_mul_le_mul_left (a := S) _ hS
    have := mul_le_mul_of_nonneg_right hdupper hzpos.le
    nlinarith
  have hzlower : (389970 / 1060001 : ℝ) * M ≤ z := by linarith
  have hexp : 1 / Real.exp 1 < (40320 / 109601 : ℝ) := by
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    nlinarith [Real.exp_one_gt_d9]
  have hrecip : M / Real.exp 1 ≤ (40320 / 109601 : ℝ) * M := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hexp.le hMpos.le
  constructor
  · have hmargin : (40320 / 109601 : ℝ) * M + 1 < (389970 / 1060001 : ℝ) * M := by
      linarith
    linarith
  · apply le_of_mul_le_mul_left (a := d) _ hd
    have hdm := mul_le_mul_of_nonneg_right hdlower hMpos.le
    linarith

variable {k : ℕ} (A : IntegerTemplate k)

/-- A good template edge lies above the harmonic endpoint and below the largest denominator. -/
theorem edgeLeft_window {i j : Fin k} (hij : i < j) (n M : ℕ) (S : ℝ)
    (hS : 0 < S) (hM : 100000 ≤ M)
    (hdlower : (389999 / 10000 : ℝ) ≤ (A.edgeDifference i j : ℝ) / S)
    (hdupper : (A.edgeDifference i j : ℝ) / S ≤ (1060001 / 10000 : ℝ))
    (hnlower : (38997 / 1000 : ℝ) ≤ (A.modulus * n : ℝ) / (S * M))
    (hnupper : (A.modulus * n : ℝ) / (S * M) ≤ (38999 / 1000 : ℝ))
    (hjupper : (A.point j : ℝ) / S ≤ (9 / 10000 : ℝ) * M) :
    (M : ℝ) / Real.exp 1 + 1 < A.edgeLeft i j n ∧ A.edgeLeft i j n + 1 ≤ M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hSM : 0 < S * (M : ℝ) := mul_pos hS hMpos
  have hleft : (A.edgeDifference i j : ℝ) * A.edgeLeft i j n =
      (A.modulus * n : ℝ) + A.point i := by
    exact_mod_cast A.edgeLeft_mul hij n
  have hright : (A.edgeDifference i j : ℝ) * ((A.edgeLeft i j n : ℝ) + 1) =
      (A.modulus * n : ℝ) + A.point j := by
    exact_mod_cast A.edgeRight_mul hij n
  have hwindow := edge_window_of_scaled_bounds hS
    (show (100000 : ℝ) ≤ M by exact_mod_cast hM)
    ((le_div_iff₀ hS).mp hdlower) ((div_le_iff₀ hS).mp hdupper)
    (by simpa only [mul_assoc] using (le_div_iff₀ hSM).mp hnlower)
    (by simpa only [mul_assoc] using (div_le_iff₀ hSM).mp hnupper)
    (show (0 : ℝ) ≤ A.point i by positivity)
    (by nlinarith [(div_le_iff₀ hS).mp hjupper]) hleft hright
  exact ⟨hwindow.1, by exact_mod_cast hwindow.2⟩


end Erdos287.ClassicalDI.Template145
