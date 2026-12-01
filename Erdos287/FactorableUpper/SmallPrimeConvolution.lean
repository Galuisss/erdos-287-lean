import Erdos287.FactorableUpper.Convolution
import Erdos287.DispersionExponents

/-! The actual expanded Selberg square can be convolved into each large-prime component. -/

namespace Erdos287.FactorableUpper

noncomputable section

attribute [local irreducible] sieveDimension M26

def smallPrimeCoefficient (S : BoundingSieve) (N : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun d => (Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d : ℂ),
    by simp [Selberg.expandedCoefficient, BoundingSieve.lambdaSquared]⟩

theorem smallPrimeCoefficient_support_M26 (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℕ}
    (hd : smallPrimeCoefficient S N d ≠ 0) : (d : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 8) := by
  change (Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d : ℂ) ≠ 0 at hd
  exact (Selberg.smallPrimeExpanded_support_M26 S hN (Complex.ofReal_ne_zero.mp hd)).2

theorem smallPrimeCoefficient_norm_M26 (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℕ) :
    ‖smallPrimeCoefficient S N d‖ ≤ (d.divisors.card : ℝ) ^ 2 := by
  change ‖(Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Selberg.abs_expandedCoefficient_le_divisor_sq S
    (by have := (Selberg.smallPrime_scales_M26 hN).1; omega) d

theorem smallPrimeConvolution_wellFactorable_M26 (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (w : ArithmeticFunction ℂ) (j : ℕ)
    (hw : DivisorWellFactorable j (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 8)) w) :
    DivisorWellFactorable (j + 3) (N ^ DispersionExponents.sieveLevel)
      (w * smallPrimeCoefficient S N) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 < N := by
    have := one_le_log_of_M26_quarter_le hN
    linarith [Real.log_le_sub_one_of_pos hN0]
  have hE : 1 ≤ N ^ (1 / (10 : ℝ) ^ 8) := Real.one_le_rpow hN1.le (by norm_num)
  have hDE : (N ^ (1 / (10 : ℝ) ^ 8)) ^ 2 ≤ N ^ DispersionExponents.sieveLevel := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DispersionExponents.sieveLevel])
  have hlevel : N ^ DispersionExponents.sieveLevel / N ^ (1 / (10 : ℝ) ^ 8) =
      N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 8) :=
    (Real.rpow_sub hN0 _ _).symm
  have hw' : DivisorWellFactorable j
      (N ^ DispersionExponents.sieveLevel / N ^ (1 / (10 : ℝ) ^ 8)) w := by
    rwa [hlevel]
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    convolve_wellFactorable w (smallPrimeCoefficient S N) hE hDE hw'
      (fun d hd => smallPrimeCoefficient_support_M26 S hN hd)
      (smallPrimeCoefficient_norm_M26 S hN)

end

end Erdos287.FactorableUpper
