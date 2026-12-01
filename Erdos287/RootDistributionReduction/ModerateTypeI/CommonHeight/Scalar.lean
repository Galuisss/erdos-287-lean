import Erdos287.RootDistributionReduction.ModerateTypeI.PowerHeight

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIPowerHeight_mono_modulus {N M Q Q' : ℝ} (hN : 0 ≤ N) (hM : 0 < M) (hQ : Q ≤ Q') :
    typeIPowerHeight N M Q ≤ typeIPowerHeight N M Q' := by
  unfold typeIPowerHeight
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (div_le_div_of_nonneg_right hQ hM.le)) (by positivity)

theorem power_ratio_scaled_antitone {Q H₀ H : ℝ} (hQ : 0 ≤ Q) (hH₀ : 0 < H₀) (hH : H₀ ≤ H)
    {J : ℕ} (hJ : 1 ≤ J) : (Q / H) ^ J * H ≤ (Q / H₀) ^ J * H₀ := by
  obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  subst J
  have he (t : ℝ) (ht : 0 < t) : (Q / t) ^ (k + 1) * t = Q * (Q / t) ^ k := by
    rw [pow_succ, mul_assoc, div_mul_cancel₀ Q ht.ne', mul_comm]
  rw [he H (hH₀.trans_le hH), he H₀ hH₀]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hQ (hH₀.trans_le hH).le) (div_le_div_of_nonneg_left hQ hH₀ hH) k) hQ

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIPowerHeight_common_tail_budget_M26 {N M Q A H : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (hQ : 1 ≤ Q) (hA : 0 ≤ A) (hH : typeIPowerHeight N M Q ≤ H)
    (hder : M ^ DICutoff.order * A ≤ M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18)) :
    8 * Q⁻¹ * A * (Q / H) ^ DICutoff.order * H ≤ N ^ (-100 : ℝ) := by
  have hH₀ : 0 < typeIPowerHeight N M Q := (by norm_num : (0 : ℝ) < 2).trans_le
    (typeIPowerHeight_ge_two (M := M) (Q := Q) (one_lt_of_M26_quarter_le hN).le)
  have he := power_ratio_scaled_antitone (by linarith only [hQ] : 0 ≤ Q) hH₀ hH
    (by norm_num [DICutoff.order] : 1 ≤ DICutoff.order)
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * Q⁻¹ * A by positivity)
  calc
    _ ≤ 8 * Q⁻¹ * A * (Q / typeIPowerHeight N M Q) ^ DICutoff.order * typeIPowerHeight N M Q := by
      simpa only [mul_assoc] using hm
    _ ≤ _ := typeIPowerHeight_tail_budget_M26 hN hM hMN hQ hA hder

end

end Erdos287.PairPrimeMoment
