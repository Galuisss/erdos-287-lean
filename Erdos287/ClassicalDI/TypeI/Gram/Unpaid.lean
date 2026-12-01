import Erdos287.ClassicalDI.TypeI.Gram.FiveTerms

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment

theorem gramTypeI_models_unpaid {x θ ξ ρ m A d w z : ℝ}
    (hx : 1 ≤ x) (h : TypeIRegion θ ξ ρ m) (hA : 0 ≤ A) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hdiag : d ^ 2 ≤ A ^ 2 * ((x ^ θ) ^ (3 : ℕ) * x ^ (ξ - ρ) / x ^ m))
    (hfourth : w ^ 4 ≤ A ^ 4 * ((x ^ θ) ^ (3 : ℕ) *
      typeIFourthSum (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ m) x))
    (hz : z ≤ d + w) :
    z ≤ A * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i := by
  have hx0 := zero_lt_one.trans_le hx
  rw [typeI_diagonal_rpow hx0] at hdiag
  have hd' : d ≤ A * x ^ gramTypeIExponents θ ξ ρ m 0 := by
    apply (sq_le_sq₀ hd (by positivity)).mp
    simpa only [mul_pow, ← Real.rpow_mul_natCast hx0.le, typeIExponents,
      gramTypeIExponents, Matrix.cons_val_zero, Nat.cast_ofNat, mul_comm] using hdiag
  rw [gramTypeI_fourth_sum_rpow hx0] at hfourth
  have hw' := typeI_fourth_root_sum (fun i : Fin 4 => gramTypeIExponents θ ξ ρ m i.succ)
    hx0 hA hw hfourth
  rw [Fin.sum_univ_succ, mul_add]
  exact hz.trans (add_le_add hd' hw')

theorem normalized_gram_five_unpaid {x θ ξ ρ m D d R₀ C H a F K L : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m)
    (hD : 0 ≤ D) (hd : 1 ≤ d) (hR₀ : 0 < R₀) (hC : 0 < C) (hH : 0 ≤ H)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hF : 0 ≤ F) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hDc : D ≤ L * x / x ^ m) (hFc : F ≤ L * x ^ θ) (hCc : C ≤ L * x ^ (ξ - ρ))
    (hheightD : a ^ 2 * H ≤ F * d ^ 2 * R₀ * C / x ^ m)
    (hheightF : a ^ 4 * H ^ 2 ≤ (F * d ^ 2 * R₀ * C / x ^ m) ^ 2 * a)
    (hHR : H ≤ x ^ θ * x ^ ρ)
    (hnatural : a * H ≤ L ^ (3 : ℕ) * (x ^ θ * x ^ ρ * x ^ (ξ - ρ) / x ^ m))
    (hKcap : K ≤ L ^ (6 : ℕ) * CorrectedBound.correctedKSq (x ^ θ) ((x ^ ρ) ^ 2)
      (x ^ ρ * H) (x ^ (ξ - ρ)) (x / x ^ m))
    :
    Real.sqrt (diagonalLengthTerm (x ^ θ) D (x ^ m) d R₀ C x H a) +
      Real.sqrt (Real.sqrt (nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K)) ≤
        (2 * L ^ (4 : ℕ)) * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hL0 : 0 ≤ L := by linarith
  have hA : 0 ≤ 2 * L ^ (4 : ℕ) := by positivity
  have hL2 : L ^ (2 : ℕ) ≤ 2 * L ^ (4 : ℕ) :=
    (pow_le_pow_right₀ hL (by norm_num : (2 : ℕ) ≤ 4)).trans (by nlinarith [pow_nonneg hL0 4])
  have hA2 : L ^ (4 : ℕ) ≤ (2 * L ^ (4 : ℕ)) ^ (2 : ℕ) := by
    simpa only [← pow_mul, Nat.reduceMul] using pow_le_pow_left₀ (pow_nonneg hL0 2) hL2 2
  have hA4 : 2 * L ^ (13 : ℕ) ≤ (2 * L ^ (4 : ℕ)) ^ (4 : ℕ) := by
    calc
      _ ≤ 16 * L ^ (16 : ℕ) := mul_le_mul (by norm_num : (2 : ℝ) ≤ 16)
        (pow_le_pow_right₀ hL (by norm_num : (13 : ℕ) ≤ 16)) (pow_nonneg hL0 _) (by norm_num)
      _ = _ := by ring
  have hdiag := diagonalLengthTerm_bound (Real.rpow_nonneg hx0.le θ) hD
    (Real.rpow_pos_of_pos hx0 m) hd hR₀ hC hx0 hF hL (Real.rpow_nonneg hx0.le (ξ - ρ))
    hDc hFc hCc hheightD
  have hoff := nonzeroLengthFourth_four_terms (Real.rpow_nonneg hx0.le θ) hD
    (Real.rpow_pos_of_pos hx0 m) hd hR₀ hC hx0 ha0 ha1 hF hL hK
    (Real.rpow_nonneg hx0.le ρ) (Real.rpow_nonneg hx0.le (ξ - ρ)) hH hHR hDc hFc hheightF hnatural hKcap
  have hd0 : 0 ≤ diagonalLengthTerm (x ^ θ) D (x ^ m) d R₀ C x H a := by
    unfold diagonalLengthTerm outerGramFactor
    positivity
  have hw0 : 0 ≤ nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K := by
    unfold nonzeroLengthFourth
    positivity
  apply gramTypeI_models_unpaid hx1 h hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _ _ le_rfl
  · rw [Real.sq_sqrt hd0]
    exact hdiag.trans (mul_le_mul_of_nonneg_right hA2 (by positivity))
  · rw [show Real.sqrt (Real.sqrt (nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K)) ^ (4 : ℕ) =
        nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
            Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hw0]]
    exact hoff.trans (mul_le_mul_of_nonneg_right hA4 (by unfold typeIFourthSum; positivity))


end
end Erdos287.ClassicalDI.TypeI.Gram
