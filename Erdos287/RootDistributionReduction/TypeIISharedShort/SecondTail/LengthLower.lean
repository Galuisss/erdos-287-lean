import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.LowerScale

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_second_C_lower_M26 {N V C b : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hV : N ^ (2 * sieveDelta) ≤ V)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hbN : b ≤ N ^ DITail.omega)
    (d : ℕ) (hd : (d : ℝ) ≤ N ^ DITail.omega) (hVC : V ≤ b * d * C) :
    N ^ (1 / 10000 : ℝ) ≤ C := by
  have hN0 := pos_of_M26_quarter_le hN
  have hbd : b * (d : ℝ) ≤ N ^ (2 * DITail.omega) := by
    apply (mul_le_mul hbN hd (Nat.cast_nonneg d) (Real.rpow_nonneg hN0.le _)).trans_eq
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hbound : N ^ (2 * sieveDelta) ≤ N ^ (2 * DITail.omega) * C :=
    hV.trans (hVC.trans (mul_le_mul_of_nonneg_right hbd hC))
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN0 (2 * DITail.omega))).mp
  calc
    N ^ (2 * DITail.omega) * N ^ (1 / 10000 : ℝ) =
        N ^ (2 * DITail.omega + 1 / 10000 : ℝ) := (Real.rpow_add hN0 _ _).symm
    _ ≤ N ^ (2 * sieveDelta) :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num [DITail.omega, sieveDelta])
    _ ≤ _ := hbound

end
end Erdos287.PairPrimeMoment
