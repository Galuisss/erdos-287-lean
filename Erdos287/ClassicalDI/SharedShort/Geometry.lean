import Erdos287.ClassicalDI.Payment.NativeGeometry

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open CorrectedBound Payment

/-- Both classical terms survive the correction and the comparison of physical lengths. -/
theorem correctedKSq_le_four_nonzero_add_correction {U v W C D : ℝ}
    (hU : 0 ≤ U) (hv : 0 ≤ v) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hWL : W ≤ U * v) (hCDU : C ≤ D * U) :
    correctedKSq U v W C D ≤ 4 * nonzeroKSq U v C D + D ^ 2 * W * U := by
  have hsum : U * v + W ≤ 2 * (U * v) := by linarith
  have hcsum : C + D * U ≤ 2 * (D * U) := by linarith
  have hsquare : ((U * v + W) * U) ≤ (2 * U * Real.sqrt v) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv]
    nlinarith [mul_le_mul_of_nonneg_right hsum hU, mul_nonneg (sq_nonneg U) hv]
  have hsqrt : Real.sqrt ((U * v + W) * U) ≤ 2 * U * Real.sqrt v :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hsquare⟩
  have hfirst : C * v * (U * v + W) * (C + D * U) ≤
      4 * (C * D * U ^ 2 * v ^ 2) := by
    calc
      _ ≤ C * v * (2 * (U * v)) * (2 * (D * U)) := by gcongr
      _ = _ := by ring
  have hsecond : C ^ 2 * D * v * Real.sqrt ((U * v + W) * U) ≤
      2 * (C ^ 2 * D * U * v * Real.sqrt v) := by
    have hh := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ C ^ 2 * D * v by positivity)
    convert hh using 1 <;> ring
  have hz : 0 ≤ C ^ 2 * D * U * v * Real.sqrt v := by positivity
  unfold correctedKSq nonzeroKSq
  linarith

theorem correctedKSq_native_geometry {Q R V U v W D C b : ℝ}
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V)
    (hU0 : 0 ≤ U) (hv0 : 0 ≤ v) (hD0 : 0 ≤ D) (hC0 : 0 ≤ C) (hW0 : 0 ≤ W)
    (hU : U ≤ b * Q * V ^ 2) (hv : v ≤ b * Q)
    (hD : D ≤ b * R) (hC : C ≤ b * R * V)
    (hW : W ≤ U * v) (hCDU : C ≤ D * U) :
    correctedKSq U v W C D ≤ 5 * b ^ 6 * typeIISpectralShape Q R V := by
  have hn := nonzeroKSq_native_geometry hb (zero_le_one.trans hQ) hR (zero_le_one.trans hV)
    hU0 hv0 hD0 hC0 hU hv hD hC
  have hc := correction_native_geometry hb hQ hR hV hU0 hv0 hD0 hW0 hU hv hD hW
  have hs : b ^ 6 * (Q ^ 4 * R ^ 2 * V ^ 5) ≤ b ^ 6 * typeIISpectralShape Q R V := by
    unfold typeIISpectralShape
    have he : 0 ≤ Q ^ 2 * Real.sqrt Q * R ^ 3 * V ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (by positivity)
  exact (correctedKSq_le_four_nonzero_add_correction hU0 hv0 hW0 hC0 hD0 hW hCDU).trans
    (by linarith [hc.trans hs])

def spectralSource (Q R V H : ℝ) : ℝ :=
  Q * R * V ^ 3 * Real.sqrt V * H + Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H

theorem spectralShape_mass_le_square {Q R V H : ℝ}
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 ≤ V) (hH : 0 ≤ H) :
    typeIISpectralShape Q R V * (V ^ 2 * H ^ 2 / Q ^ 2) ≤ spectralSource Q R V H ^ 2 := by
  have heQ : (Q ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Q := by
    rw [← Real.rpow_mul_natCast hQ.le]
    norm_num only [Nat.cast_ofNat, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact (Real.sqrt_eq_rpow Q).symm
  have he : typeIISpectralShape Q R V * (V ^ 2 * H ^ 2 / Q ^ 2) =
      (Q * R * V ^ 3 * Real.sqrt V * H) ^ 2 +
        (Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H) ^ 2 := by
    unfold typeIISpectralShape
    simp only [mul_pow, heQ, Real.sq_sqrt hV, Real.sq_sqrt hR]
    field_simp
    <;> ring
  rw [he]
  unfold spectralSource
  have hcross : 0 ≤ (Q * R * V ^ 3 * Real.sqrt V * H) *
      (Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H) := by positivity
  nlinarith only [hcross]

end
end Erdos287.ClassicalDI.SharedShort
