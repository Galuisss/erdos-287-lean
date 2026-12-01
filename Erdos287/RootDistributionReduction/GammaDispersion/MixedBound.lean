import Erdos287.RootDistributionReduction.GammaDispersion.MixedNonzero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap ArithmeticFunction.Moebius

attribute [local instance] lcmNeZero

theorem pairMixedNonzero_bound (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₁.Coprime q₁) {M B J D : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 < D)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hbound : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1)
    (hI : (∫ x : ℝ, ‖ψ x‖) ≤ J)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      pairDispersionFrequency (true, false) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      (q₂.divisors.card : ℝ) / q₂.totient *
        (4 * B * q₁ * D / M + ((Y : ℝ) + J) / ((q₁ : ℝ) * D) + 2) := by
  let E : ℝ := 4 * B * q₁ * D / M + ((Y : ℝ) + J) / ((q₁ : ℝ) * D) + 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hq₁ : (0 : ℝ) < q₁ := by exact_mod_cast NeZero.pos q₁
  have hdiv (d : ℕ) (hd : d ∈ q₂.divisors) :
      ‖periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d)‖ ≤ E := by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (NeZero.pos q₂)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    by_cases hm : m.Coprime q₁
    · by_cases hqd : q₁.Coprime d
      · rw [mixedDivisorNonzero_eq_progression ψ Y q₁ q₂ c₁ m d (Nat.mem_divisors.mp hd).1 hc hm hqd hψ]
        letI : NeZero (q₁ * d) := ⟨(Nat.mul_pos (NeZero.pos q₁) hdpos).ne'⟩
        by_cases hsmall : (d : ℝ) ≤ D
        · have he := schwartz_progression_error_scaled ψ hM (q₁ * d)
            (Nat.mul_pos (NeZero.pos q₁) hdpos) (mixedDivisorClass q₁ c₁ m d hqd) htwo
          simp only [Nat.cast_mul] at he
          apply he.trans
          have hs := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4 * B * (q₁ : ℝ))) hM.le
          apply (show 4 * B * ((q₁ : ℝ) * d) / M ≤ 4 * B * q₁ * D / M from by
            simpa only [mul_assoc] using hs).trans
          dsimp only [E]
          linarith [show 0 ≤ ((Y : ℝ) + J) / ((q₁ : ℝ) * D) by positivity]
        · have he := schwartz_progression_error_count ψ Y (q₁ * d)
            (mixedDivisorClass q₁ c₁ m d hqd) hψ hbound hI
          simp only [Nat.cast_mul] at he
          apply he.trans
          have hquot : ((Y : ℝ) + J) / ((q₁ : ℝ) * d) ≤ ((Y : ℝ) + J) / ((q₁ : ℝ) * D) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hq₁ hD)
              (mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hq₁.le)
          dsimp only [E]
          linarith [show 0 ≤ 4 * B * (q₁ : ℝ) * D / M by positivity]
      · rw [mixedDivisorNonzero_zero_of_not_coprime ψ q₁ q₂ c₁ m d hc (fun hdq ↦ hqd hdq.symm), norm_zero]
        exact hE
    · rw [mixedDivisorNonzero_zero_of_nonunit ψ q₁ q₂ c₁ m d hc hm, norm_zero]
      exact hE
  have hsum : ‖∑ d ∈ q₂.divisors, (μ d : ℂ) *
      periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d)‖ ≤
        (q₂.divisors.card : ℝ) * E := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _d ∈ q₂.divisors, E := by
        apply sum_le_sum
        intro d hd
        rw [norm_mul]
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by norm_cast; exact ArithmeticFunction.abs_moebius_le_one
        exact (mul_le_mul hμ (hdiv d hd) (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hscalar : ‖(q₂.totient : ℂ)⁻¹ * (if n.Coprime q₂ then 1 else 0)‖ ≤ (q₂.totient : ℝ)⁻¹ := by
    split_ifs <;> simp only [mul_one, mul_zero, norm_zero, norm_inv, Complex.norm_natCast]
    · exact le_rfl
    · positivity
  rw [pairMixedNonzero_moebius, norm_mul]
  apply (mul_le_mul hscalar hsum (norm_nonneg _) (by positivity)).trans_eq
  dsimp only [E]
  ring

end

end Erdos287.PairPrimeMoment
