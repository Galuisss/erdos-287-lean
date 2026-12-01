import Erdos287.ClassicalDI.CorrectedBound.Rectangles

namespace Erdos287.ClassicalDI.Payment

noncomputable section

open CorrectedBound

def typeIISpectralShape (Q R V : ℝ) : ℝ :=
  Q ^ 4 * R ^ 2 * V ^ 5 + Q ^ 2 * Real.sqrt Q * R ^ 3 * V ^ 4

theorem nonzeroKSq_native_geometry {Q R V U v D C b : ℝ}
    (hb : 1 ≤ b) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hU0 : 0 ≤ U) (hv0 : 0 ≤ v) (hD0 : 0 ≤ D) (hC0 : 0 ≤ C)
    (hU : U ≤ b * Q * V ^ 2) (hv : v ≤ b * Q) (hD : D ≤ b * R) (hC : C ≤ b * R * V) :
    nonzeroKSq U v C D ≤ b ^ 6 * typeIISpectralShape Q R V := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hb2 : b ≤ b ^ 2 := by nlinarith only [hb, sq_nonneg (b - 1)]
  have hvb : v ≤ b ^ 2 * Q := hv.trans (mul_le_mul_of_nonneg_right hb2 hQ)
  have hsqrt : Real.sqrt v ≤ b * Real.sqrt Q := by
    have hs := Real.sqrt_le_sqrt hvb
    simpa only [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb0] using hs
  unfold nonzeroKSq
  calc
    _ ≤ (b * R * V) * (b * R) * (b * Q * V ^ 2) ^ 2 * (b * Q) ^ 2 +
        (b * R * V) ^ 2 * (b * R) * (b * Q * V ^ 2) * (b * Q) * (b * Real.sqrt Q) := by
      gcongr
    _ = _ := by unfold typeIISpectralShape; ring

theorem correction_native_geometry {Q R V U v D W b : ℝ}
    (hb : 1 ≤ b) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V)
    (hU0 : 0 ≤ U) (hv0 : 0 ≤ v) (hD0 : 0 ≤ D) (hW0 : 0 ≤ W)
    (hU : U ≤ b * Q * V ^ 2) (hv : v ≤ b * Q) (hD : D ≤ b * R) (hW : W ≤ U * v) :
    D ^ 2 * W * U ≤ b ^ 6 * (Q ^ 4 * R ^ 2 * V ^ 5) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  calc
    _ ≤ (b * R) ^ 2 * ((b * Q * V ^ 2) * (b * Q)) * (b * Q * V ^ 2) := by
      gcongr
      exact hW.trans (mul_le_mul hU hv hv0 (by positivity))
    _ = b ^ 5 * Q ^ 3 * R ^ 2 * V ^ 4 := by ring
    _ ≤ _ := by
      have he : 1 ≤ b * Q * V := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hb hQ) hV
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ b ^ 5 * Q ^ 3 * R ^ 2 * V ^ 4 by positivity)
      nlinarith only [hh]

end

end Erdos287.ClassicalDI.Payment
