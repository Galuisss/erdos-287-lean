import Erdos287.RootDistributionReduction.CanonicalRootClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

theorem canonical_modulus_shared_factor (A W aux r short : ℕ) :
    A * (W * aux * (r * short)) = (A * W * short) * (aux * r) := by ring

theorem canonical_double_lcm (A W aux₁ aux₂ r₁ r₂ short : ℕ) :
    Nat.lcm (A * (W * aux₁ * (r₁ * short))) (A * (W * aux₂ * (r₂ * short))) =
      (A * W * short) * Nat.lcm (aux₁ * r₁) (aux₂ * r₂) := by
  rw [canonical_modulus_shared_factor, canonical_modulus_shared_factor, Nat.lcm_mul_left]

theorem canonical_double_gcd (A W aux₁ aux₂ r₁ r₂ short : ℕ) :
    Nat.gcd (A * (W * aux₁ * (r₁ * short))) (A * (W * aux₂ * (r₂ * short))) =
      (A * W * short) * Nat.gcd (aux₁ * r₁) (aux₂ * r₂) := by
  rw [canonical_modulus_shared_factor, canonical_modulus_shared_factor, Nat.gcd_mul_left]

/-- The four cross-label overlaps are exactly the residual common factor. -/
theorem four_label_gcd (aux₁ aux₂ r₁ r₂ : ℕ) (h₁ : aux₁.Coprime r₁) (h₂ : aux₂.Coprime r₂) :
    Nat.gcd (aux₁ * r₁) (aux₂ * r₂) =
      Nat.gcd aux₁ aux₂ * Nat.gcd aux₁ r₂ * Nat.gcd r₁ aux₂ * Nat.gcd r₁ r₂ := by
  rw [h₁.mul_gcd, Nat.Coprime.gcd_mul aux₁ h₂, Nat.Coprime.gcd_mul r₁ h₂]
  ring

theorem canonical_double_gcd_four_labels (A W aux₁ aux₂ r₁ r₂ short : ℕ)
    (h₁ : aux₁.Coprime r₁) (h₂ : aux₂.Coprime r₂) :
    Nat.gcd (A * (W * aux₁ * (r₁ * short))) (A * (W * aux₂ * (r₂ * short))) =
      (A * W * short) * (Nat.gcd aux₁ aux₂ * Nat.gcd aux₁ r₂ * Nat.gcd r₁ aux₂ * Nat.gcd r₁ r₂) := by
  rw [canonical_double_gcd, four_label_gcd _ _ _ _ h₁ h₂]

theorem canonical_double_gcd_le (A W aux₁ aux₂ r₁ r₂ short : ℕ)
    (h₁ : aux₁.Coprime r₁) (h₂ : aux₂.Coprime r₂) {Y : ℝ}
    (hqq : (Nat.gcd aux₁ aux₂ : ℝ) ≤ Y) (hqr : (Nat.gcd aux₁ r₂ : ℝ) ≤ Y)
    (hrq : (Nat.gcd r₁ aux₂ : ℝ) ≤ Y) (hrr : (Nat.gcd r₁ r₂ : ℝ) ≤ Y) :
    (Nat.gcd (A * (W * aux₁ * (r₁ * short))) (A * (W * aux₂ * (r₂ * short))) : ℝ) ≤
      (A * W * short : ℕ) * Y ^ (4 : ℕ) := by
  have hY : 0 ≤ Y := (Nat.cast_nonneg _).trans hqq
  rw [canonical_double_gcd_four_labels _ _ _ _ _ _ _ h₁ h₂, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  calc
    _ ≤ Y * Y * Y * Y := by gcongr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
