import Erdos287.ClassicalDI.CorrectedBound.Monomials

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

theorem mul_sqrt_eq_three_halves {V : ℝ} (hV : 0 ≤ V) :
    V * Real.sqrt V = V ^ (3 / 2 : ℝ) := by
  rw [Real.rpow_div_two_eq_sqrt (3 : ℝ) hV, Real.rpow_ofNat]
  rw [show (Real.sqrt V) ^ (3 : ℕ) = (Real.sqrt V) ^ 2 * Real.sqrt V by ring,
    Real.sq_sqrt hV]

theorem nonzeroKSq_eq_report {V : ℝ} (hV : 0 ≤ V) (U C D : ℝ) :
    nonzeroKSq U V C D =
      C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V ^ (3 / 2 : ℝ) := by
  unfold nonzeroKSq
  rw [← mul_sqrt_eq_three_halves hV]
  ring

theorem nonzeroKSq_typeI {R : ℝ} (hR : 0 ≤ R) (Q S x M : ℝ) :
    nonzeroKSq Q (R ^ 2) S (x / M) =
      Q ^ 2 * R ^ 4 * S * x / M + Q * R ^ 3 * S ^ 2 * x / M := by
  unfold nonzeroKSq
  rw [Real.sqrt_sq hR]
  ring

theorem typeI_relative_nonzero {Q R S x M : ℝ} (hR : 0 ≤ R)
    (hx : 0 < x) (hM : 0 < M) :
    (Q ^ 3 / x ^ 2) * nonzeroKSq Q (R ^ 2) S (x / M) =
      Q ^ 5 * R ^ 4 * S / (x * M) + Q ^ 4 * R ^ 3 * S ^ 2 / (x * M) := by
  rw [nonzeroKSq_typeI hR]
  field_simp

theorem typeI_relative_correction {Q R S x M : ℝ}
    (hx : 0 < x) (hM : 0 < M) :
    (Q ^ 3 / x ^ 2) * ((x / M) ^ 2 * (R * (Q * R * S / M)) * Q) =
      Q ^ 5 * R ^ 2 * S / M ^ 3 := by
  field_simp

theorem nonzeroKSq_typeII (Q R V : ℝ) :
    nonzeroKSq (Q * V ^ 2) Q (R * V) R =
      Q ^ 4 * R ^ 2 * V ^ 5 + Q ^ 2 * Real.sqrt Q * R ^ 3 * V ^ 4 := by
  unfold nonzeroKSq
  ring

theorem typeII_correction_le {Q R V W : ℝ} (hQ : 0 ≤ Q)
    (hW : W ≤ Q ^ 2 * V ^ 2) :
    R ^ 2 * W * (Q * V ^ 2) ≤ Q ^ 3 * R ^ 2 * V ^ 4 := by
  have hh := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ R ^ 2 * (Q * V ^ 2) by positivity)
  convert hh using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
