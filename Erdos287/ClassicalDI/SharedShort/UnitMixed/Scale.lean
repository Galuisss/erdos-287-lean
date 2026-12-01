import Erdos287.ClassicalDI.SharedShort.UnitZero.ScaleStrong

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem nonSquare_energy_sqrt {N M V F E : ℝ} (hN : 0 < N)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hF : 0 < F)
    (hE : E ≤ (M * V) ^ 2 / F * N ^ (-1 / 10 : ℝ)) :
    Real.sqrt E ≤ M * V / Real.sqrt F * N ^ (-1 / 20 : ℝ) := by
  apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  apply hE.trans_eq
  have he : N ^ (-1 / 10 : ℝ) = (N ^ (-1 / 20 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  simp only [he, mul_pow, div_pow, Real.sq_sqrt hF.le]

theorem nonSquare_power_decay_marked_M0 {N x : ℝ} (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hxN : N ≤ x)
    (hx : x ≤ 100 * A.modulus * N) :
    N ^ (-1 / 20 : ℝ) ≤ Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hv0 : 0 ≤ Real.log N := by linarith only [hv]
  have hs : Real.sqrt (Real.log N) ≤ Real.log N := by
    apply (Real.sqrt_le_iff).mpr ⟨hv0, ?_⟩
    nlinarith only [hv]
  apply le_trans _ (UnitZero.zero_sqrt_decay_marked_strong_M0 A hD hN hxN hx)
  rw [Real.rpow_def_of_pos (Threshold.pos_of_quarter_le hN)]
  exact Real.exp_le_exp.mpr (by linarith only [hs, hv0])

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
