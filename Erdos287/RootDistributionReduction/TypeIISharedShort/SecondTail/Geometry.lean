import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_second_physical_scale_lower {N D C U v P T K : ℝ}
    (hN : 0 < N) (hD : 1 ≤ D) (hC : 1 ≤ C) (hv : 1 ≤ v)
    (hU : 0 < U) (hP : 0 < P) (hT : 0 < T)
    (hPcap : P ≤ 2 * DITail.height N v C D) (hTL : T ≤ U * v)
    (hK : 0 ≤ K) (hbudget : 80 * Real.pi ^ 2 * K ^ 2 * N ^ DITail.omega ≤ C) :
    K ≤ v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hpow : 0 < N ^ DITail.omega := Real.rpow_pos_of_pos hN _
  have hmax : max 1 (v * C / D) ≤ v * C :=
    max_le (one_le_mul_of_one_le_of_one_le hv hC) (div_le_self (by positivity) hD)
  have hP' : P ≤ 20 * N ^ DITail.omega * (v * C) := by
    apply hPcap.trans
    unfold DITail.height
    nlinarith only [mul_le_mul_of_nonneg_left hmax (show 0 ≤ 20 * N ^ DITail.omega by positivity)]
  have hPT : P * T ≤ 20 * N ^ DITail.omega * U * v ^ 2 * C := by
    calc
      _ ≤ (20 * N ^ DITail.omega * (v * C)) * (U * v) :=
        mul_le_mul hP' hTL hT.le (by positivity)
      _ = _ := by ring
  let Y := v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T))
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hsq : Y ^ 2 * ((2 * Real.pi) ^ 2 * (P * T)) = U * v ^ 2 * C ^ 2 := by
    dsimp only [Y]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le,
      mul_pow, Real.sq_sqrt (mul_pos hP hT).le]
    field_simp
    <;> ring
  have hbound : C ≤ Y ^ 2 * (80 * Real.pi ^ 2 * N ^ DITail.omega) := by
    apply (mul_le_mul_iff_left₀ (show 0 < U * v ^ 2 * C by positivity)).mp
    calc
      C * (U * v ^ 2 * C) = Y ^ 2 * ((2 * Real.pi) ^ 2 * (P * T)) := by
        rw [hsq]
        ring
      _ ≤ Y ^ 2 * ((2 * Real.pi) ^ 2 * (20 * N ^ DITail.omega * U * v ^ 2 * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPT (sq_nonneg _)) (sq_nonneg _)
      _ = (Y ^ 2 * (80 * Real.pi ^ 2 * N ^ DITail.omega)) * (U * v ^ 2 * C) := by ring
  apply (sq_le_sq₀ hK hY).mp
  apply (mul_le_mul_iff_left₀ (show 0 < 80 * Real.pi ^ 2 * N ^ DITail.omega by positivity)).mp
  calc
    K ^ 2 * (80 * Real.pi ^ 2 * N ^ DITail.omega) =
        80 * Real.pi ^ 2 * K ^ 2 * N ^ DITail.omega := by ring
    _ ≤ C := hbudget
    _ ≤ _ := hbound

end
end Erdos287.PairPrimeMoment
