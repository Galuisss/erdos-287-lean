import Erdos287.ClassicalDI.TypeI.Gram.Unpaid

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment

def lengthSquare (Q D M d R C x H a K : ℝ) : ℝ :=
  outerGramFactor Q D M d R C x * a ^ 2 * (C * D * R * H + R * H * Real.sqrt K)

theorem lengthSquare_le_root_models {Q D M d R C x H a K : ℝ}
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hM : 0 ≤ M) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    lengthSquare Q D M d R C x H a K ≤
      (Real.sqrt (diagonalLengthTerm Q D M d R C x H a) +
        Real.sqrt (Real.sqrt (nonzeroLengthFourth Q D M d R C x H a K))) ^ 2 := by
  have hp : 0 ≤ outerGramFactor Q D M d R C x := by unfold outerGramFactor; positivity
  have hz : 0 ≤ diagonalLengthTerm Q D M d R C x H a := by unfold diagonalLengthTerm; positivity
  have he : Real.sqrt (nonzeroLengthFourth Q D M d R C x H a K) =
      outerGramFactor Q D M d R C x * R * H * a ^ 2 * Real.sqrt K := by
    unfold nonzeroLengthFourth
    rw [show outerGramFactor Q D M d R C x ^ 2 * R ^ 2 * H ^ 2 * a ^ 4 * K =
      (outerGramFactor Q D M d R C x * R * H * a ^ 2) ^ 2 * K by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [add_sq, Real.sq_sqrt hz, Real.sq_sqrt (Real.sqrt_nonneg _), he]
  have hcross := mul_nonneg (Real.sqrt_nonneg (diagonalLengthTerm Q D M d R C x H a))
    (Real.sqrt_nonneg (Real.sqrt (nonzeroLengthFourth Q D M d R C x H a K)))
  rw [he] at hcross
  unfold diagonalLengthTerm at hcross
  unfold lengthSquare diagonalLengthTerm
  nlinarith only [hcross]

theorem lengthSquare_unpaid {x θ ξ ρ m D d R₀ C H a F K L : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m)
    (hD : 0 ≤ D) (hd : 1 ≤ d) (hR₀ : 0 < R₀) (hC : 0 < C) (hH : 0 ≤ H)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hF : 0 ≤ F) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hDc : D ≤ L * x / x ^ m) (hFc : F ≤ L * x ^ θ) (hCc : C ≤ L * x ^ (ξ - ρ))
    (hheightD : a ^ 2 * H ≤ F * d ^ 2 * R₀ * C / x ^ m)
    (hheightF : a ^ 4 * H ^ 2 ≤ (F * d ^ 2 * R₀ * C / x ^ m) ^ 2 * a)
    (hHR : H ≤ x ^ θ * x ^ ρ)
    (hnatural : a * H ≤ L ^ (3 : ℕ) * (x ^ θ * x ^ ρ * x ^ (ξ - ρ) / x ^ m))
    (hKcap : K ≤ L ^ (6 : ℕ) * CorrectedBound.correctedKSq (x ^ θ) ((x ^ ρ) ^ 2)
      (x ^ ρ * H) (x ^ (ξ - ρ)) (x / x ^ m)) :
    lengthSquare (x ^ θ) D (x ^ m) d R₀ C x H a K ≤
      ((2 * L ^ (4 : ℕ)) * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) ^ 2 := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hb := normalized_gram_five_unpaid hx h hD hd hR₀ hC hH ha0 ha1 hF hK hL
    hDc hFc hCc hheightD hheightF hHR hnatural hKcap
  exact (lengthSquare_le_root_models (Real.rpow_nonneg hx0.le _) hD
    (Real.rpow_nonneg hx0.le _) (by linarith) hR₀.le hC.le hx0.le hH hK).trans
      (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hb 2)

end
end Erdos287.ClassicalDI.TypeI.Gram
