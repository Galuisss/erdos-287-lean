import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem actualUnitSplitLabelCommonTruncation_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M H : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (ψ : 𝓢(ℝ, ℂ)) (B v s aux r : ℕ) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (hQN : ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s)) : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hH : typeIPowerHeight N M ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s)) : ℕ) : ℝ) ≤ H) :
    ‖(∑ u ∈ Icc 0 B, ψ u * actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) (u * v)) -
      actualUnitSplitLabelCommonTruncation A e N hN f ψ H s aux r v‖ ≤ N ^ (-96 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  unfold actualUnitLabelShortRow actualUnitSplitLabelCommonTruncation
  by_cases h : actualPoissonLabelGood A e N s aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (unitRootCommonCutoff_tail_M26 _ _ hN hM hMN ψ B Q v _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux (r * s) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha)
      hQN hψ hder hH).trans
    have hm := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux r h.1 h.2.1 h.2.2.1
      (Nat.pos_of_mul_pos_right h.2.2.2.1) hrN
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-97 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = N ^ (-97 + 2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · simp only [dite_eq_right h, mul_zero, sum_const_zero, sub_self, norm_zero]
    positivity


end

end Erdos287.PairPrimeMoment
