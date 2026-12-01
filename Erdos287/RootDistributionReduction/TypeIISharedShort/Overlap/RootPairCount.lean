import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.RootCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem typeIIShared_root_pair_norm_eq_product_count {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u m n aux₁ r₁ aux₂ r₂ : ℕ) [NeZero (r₁ * short)] [NeZero (r₂ * short)]
    (hm : 1 ≤ u * m) (hn : 1 ≤ u * n)
    (haux₁ : aux₁.Coprime (preSieveModulus U A.modulus)) (haux₁0 : 0 < aux₁)
    (haux₂ : aux₂.Coprime (preSieveModulus U A.modulus)) (haux₂0 : 0 < aux₂)
    (hmain₁ : (r₁ * short).Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : (r₂ * short).Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime (r₁ * short))
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime (r₂ * short)) :
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short))
    (∑ a ∈ retainedAuxiliaryRoots A e aux₁, ∑ b ∈ retainedAuxiliaryRoots A e aux₂,
      if (u : ZMod q₁) * (m : ZMod q₁) =
          (canonicalPrimeResidue A U e aux₁ (r₁ * short) a haux₁ hmain₁ : ZMod q₁) ∧
        (u : ZMod q₂) * (n : ZMod q₂) =
          (canonicalPrimeResidue A U e aux₂ (r₂ * short) b haux₂ hmain₂ : ZMod q₂)
      then ‖retainedRootWFWeight A U e lam f aux₁ r₁ haux₁ a *
        star (retainedRootWFWeight A U e lam f aux₂ r₂ haux₂ b)‖ else 0) =
      ‖rootColumnCoefficient A U e lam f short u m aux₁ r₁‖ *
        ‖rootColumnCoefficient A U e lam f short u n aux₂ r₂‖ := by
  dsimp only
  rw [← typeIIShared_root_column_norm_eq_product_count A U e lam f short u m aux₁ r₁ hm
    haux₁ haux₁0 hmain₁ hslope₁,
    ← typeIIShared_root_column_norm_eq_product_count A U e lam f short u n aux₂ r₂ hn
      haux₂ haux₂0 hmain₂ hslope₂, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  split_ifs <;> simp_all only [norm_mul, norm_star, mul_zero, zero_mul,
    and_self, not_true_eq_false, true_and, and_true, false_and, and_false]

end
end Erdos287.PairPrimeMoment
