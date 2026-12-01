import Erdos287.RootDistributionReduction.ActualUnitRows
import Erdos287.RootDistributionReduction.UnitRootTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitRootPairDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    unitRootDensity (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ h.2.2.1)
      M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V β
  else 0

theorem actualUnitRootPairCutoff_truncated_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux₁ r₁ aux₂ r₂ : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrN₁ : (r₁ : ℝ) ≤ N ^ 3) (hrN₂ : (r₂ : ℝ) ≤ N ^ 3)
    (hmain₁ : ((r₁ * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (hmain₂ : ((r₂ * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    ‖actualUnitRootPairCutoff A e N hN f short aux₁ r₁ aux₂ r₂ M V β -
      (actualUnitRootPairDensity A e N hN f short aux₁ r₁ aux₂ r₂ M V β +
        actualUnitRootPairFrequencySum A e N hN f short aux₁ r₁ aux₂ r₂ M V β)‖ ≤
      N ^ (-82 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2 := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  unfold actualUnitRootPairCutoff actualUnitRootPairDensity actualUnitRootPairFrequencySum
  split_ifs with h
  · letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    have hq₁ : (q₁ : ℝ) ≤ N ^ 3 := (canonical_prime_modulus_le_small_power_M26 A e hD hN h.1.2.2.1 hmain₁).trans (by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (11 / 20 : ℝ) ≤ (3 : ℕ)))
    have hq₂ : (q₂ : ℝ) ≤ N ^ 3 := (canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.2.1 hmain₂).trans (by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (11 / 20 : ℝ) ≤ (3 : ℕ)))
    apply (unitRootPairCutoff_truncated_M26 _ _ _ _ hN hM hMN q₁ q₂ _ _
      (fun x hx ↦ canonicalPrimeResidue_coprime A _ e aux₁ (r₁ * short) x h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2 hx)
      (fun x hx ↦ canonicalPrimeResidue_coprime A _ e aux₂ (r₂ * short) x h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 hx)
      hq₁ hq₂ V β).trans
    have hmass₁ := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux₁ r₁ h.1.1 h.1.2.1 h.1.2.2.1 hr₁ hrN₁
    have hmass₂ := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux₂ r₂ h.2.1 h.2.2.1 h.2.2.2.1 hr₂ hrN₂
    calc
      _ ≤ (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) *
          N ^ (-83 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2 := by gcongr
      _ = N ^ (4 / (10 : ℝ) ^ 18 - 83) * (∑ v ∈ V, ‖β v‖) ^ 2 := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (sq_nonneg _)
  · simp only [zero_add, sub_zero, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
