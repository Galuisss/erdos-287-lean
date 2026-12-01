import Erdos287.ClassicalDI.TypeI.Gram.NumericalCost

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension

private theorem determinant_exponent_le_ten {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) :
    ρ + max 0 (θ + ξ - m) + scaleSlack / 2 ≤ 10 := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm, hρ0, hρ1⟩
  rcases le_total 0 (θ + ξ - m) with ht | ht
  · rw [max_eq_right ht]
    dsimp [σ, δ, τ, b, dyadicSlack, scaleSlack] at *
    linarith
  · rw [max_eq_left ht]
    dsimp [σ, δ, τ, b, dyadicSlack, scaleSlack] at *
    linarith

theorem NativeBox.indices_budget {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ} (hN : 1 < N)
    (auxBlock : ℕ) (g : FixedScales x θ ξ ρ m) (d R₀ H₀ : ℕ) (ε : ℤ)
    (R H Cb Ns : Finset ℕ) (b : NativeBox A e N hN auxBlock g d R₀ H₀ ε R H Cb Ns)
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m) :
    ((nativeModulusIndex d R₀ + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega ∧
      ((nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀ + 1 : ℕ) : ℝ) ≤ x ^ DITail.omega := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast b.divisor_pos
  have hR0 : 0 < g.R := (Real.rpow_pos_of_pos hx0 _).trans_le g.long_lo
  have hRpos : (0 : ℝ) < R₀ := by
    rw [b.long_eq] at hR0
    exact pos_of_mul_pos_right hR0 (Nat.cast_nonneg d)
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast (show 0 < R₀ by exact_mod_cast hRpos)
  have hv0 : 1 ≤ 4 * ((d : ℝ) * R₀) ^ 2 := by
    have hh := one_le_mul_of_one_le_of_one_le hd1 hR1
    nlinarith
  have hv : 4 * ((d : ℝ) * R₀) ^ 2 ≤ x ^ (10 : ℕ) := by
    have hs : 4 * ((d : ℝ) * R₀) ^ 2 ≤ x ^ (3 : ℕ) := by
      convert b.scale_bound using 1 <;> push_cast <;> ring
    exact hs.trans (pow_le_pow_right₀ hx1 (by norm_num : (3 : ℕ) ≤ 10))
  have hw : 4 * ((actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀ ≤ x ^ (10 : ℕ) := by
    rw [← b.cap_eq]
    apply g.determinant_cap.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (determinant_exponent_le_ten h)
  exact native_indices_budget hx d R₀ H₀ (actualGramFrequency A e ε) hv0 hv
    (by simpa only [← b.cap_eq] using b.cap_one) hw

theorem NativeBox.native_cost_two_terms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ} (hN : 1 < N)
    (auxBlock : ℕ) (g : FixedScales x θ ξ ρ m) (d R₀ H₀ : ℕ) (ε : ℤ)
    (R H Cb Ns : Finset ℕ) (b : NativeBox A e N hN auxBlock g d R₀ H₀ ε R H Cb Ns)
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m) :
    nativeGramCost g R₀ H₀ (nativeModulusIndex d R₀)
      (nativeDeterminantIndex (actualGramFrequency A e ε) R₀ H₀) ≤
      nativeNumericalCost x * (g.C * g.D * R₀ * H₀ + (R₀ : ℝ) * H₀ * Real.sqrt (nativeKCap g)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hR0 : 0 ≤ g.R := (Real.rpow_nonneg hx0.le _).trans g.long_lo
  have hK : 0 ≤ nativeKCap g := CorrectedBound.correctedKSq_nonneg
    (by linarith [g.unit_lower]) (by positivity) (by linarith [b.cap_one])
    (by linarith [b.short_one]) (by linarith [b.free_one])
  have hi := b.indices_budget A e hN auxBlock g d R₀ H₀ ε R H Cb Ns hx h
  exact nativeGramCost_two_terms g hx (by linarith [b.short_one]) (by linarith [b.free_one])
    hK _ _ _ _ hi.1 hi.2

end
end Erdos287.ClassicalDI.TypeI.Gram
