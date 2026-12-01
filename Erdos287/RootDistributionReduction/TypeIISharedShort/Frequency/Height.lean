import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.WindowScale

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeIISharedFrequencyHeight (N M B : ℝ) : ℝ :=
  10 * N ^ (typeISmoothingExponent + 2 * DITail.omega) * max 1 (B / M)

theorem typeIISharedFrequencyHeight_two {N : ℝ} (hN : 1 ≤ N) (M B : ℝ) :
    2 ≤ typeIISharedFrequencyHeight N M B := by
  have h1 : 1 ≤ N ^ (typeISmoothingExponent + 2 * DITail.omega) :=
    Real.one_le_rpow hN (by norm_num [typeISmoothingExponent, DITail.omega])
  have h2 : (1 : ℝ) ≤ max 1 (B / M) := le_max_left _ _
  have hh := one_le_mul_of_one_le_of_one_le h1 h2
  unfold typeIISharedFrequencyHeight
  nlinarith only [hh]

attribute [local irreducible] sieveDimension M26

theorem typeIISharedFrequencyHeight_upper_M26 {N M B : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hB0 : 0 ≤ B) (hB : B ≤ N ^ (2 : ℕ)) :
    typeIISharedFrequencyHeight N M B ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hmax : max 1 (B / M) ≤ N ^ (2 : ℕ) :=
    max_le (one_le_pow₀ hN1) ((div_le_self hB0 hM).trans hB)
  have hfixed : (10 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 hN)
  calc
    _ ≤ N ^ DITail.omega * N ^ (typeISmoothingExponent + 2 * DITail.omega) * N ^ (2 : ℕ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfixed (Real.rpow_nonneg hN0.le _)) hmax
        ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) (by positivity)
    _ = N ^ (2 + typeISmoothingExponent + 3 * DITail.omega) := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num [typeISmoothingExponent, DITail.omega])
    _ = _ := Real.rpow_natCast N 3

theorem typeIISharedFrequencyHeight_ratio {N M B C D : ℝ}
    (hN : 1 ≤ N) (hM : 0 < M) (hD : 0 < D) (hDB : D ≤ B) (hC0 : 0 ≤ C)
    (hC : C ≤ N ^ (typeISmoothingExponent + DITail.omega)) :
    C * D / (M * typeIISharedFrequencyHeight N M B) ≤ N ^ (-DITail.omega) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let A := N ^ (typeISmoothingExponent + 2 * DITail.omega)
  have hA : 0 < A := Real.rpow_pos_of_pos hN0 _
  have hratio : D / M ≤ max 1 (B / M) :=
    (div_le_div_of_nonneg_right hDB hM.le).trans (le_max_right _ _)
  have hlow : A * (D / M) ≤ typeIISharedFrequencyHeight N M B := by
    apply (mul_le_mul_of_nonneg_left hratio hA.le).trans
    change A * max 1 (B / M) ≤ 10 * A * max 1 (B / M)
    nlinarith only [mul_nonneg hA.le
      ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left 1 (B / M)))]
  have hden : A * D ≤ M * typeIISharedFrequencyHeight N M B := by
    have hh := mul_le_mul_of_nonneg_left hlow hM.le
    convert hh using 1 <;> field_simp [hM.ne'] <;> ring
  calc
    _ ≤ C * D / (A * D) := div_le_div_of_nonneg_left (mul_nonneg hC0 hD.le) (mul_pos hA hD) hden
    _ = C / A := by field_simp [hD.ne']
    _ ≤ N ^ (typeISmoothingExponent + DITail.omega) / A := div_le_div_of_nonneg_right hC hA.le
    _ = _ := by
      dsimp only [A]
      rw [← Real.rpow_sub hN0]
      congr 1
      ring

end
end Erdos287.PairPrimeMoment
