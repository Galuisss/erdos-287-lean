import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.SingleGate
import Erdos287.RootDistributionReduction.CanonicalCoefficients
import Erdos287.RootDistributionReduction.CanonicalPoissonBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem typeIIShared_canonical_root_unique {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main m : ℕ) [NeZero main] (hm : 1 ≤ m)
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main)
    (a : ℕ) (ha : a ∈ retainedAuxiliaryRoots A e aux)
    (b : ℕ) (hb : b ∈ retainedAuxiliaryRoots A e aux)
    (hma : m ≡ canonicalPrimeResidue A U e aux main a haux hmain
      [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)])
    (hmb : m ≡ canonicalPrimeResidue A U e aux main b haux hmain
      [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)]) : a = b := by
  have h₁ := (canonicalPrimeResidue_prime_parameter A U e aux main a m hm haux hmain hslope).mp hma
  have h₂ := (canonicalPrimeResidue_prime_parameter A U e aux main b m hm haux hmain hslope).mp hmb
  have hab := h₁.2.2.1.symm.trans h₂.2.2.1
  have ha' : a < aux := mem_range.mp (mem_filter.mp ha).1
  have hb' : b < aux := mem_range.mp (mem_filter.mp hb).1
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hab

theorem typeIIShared_root_column_norm_eq_root_count {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) [NeZero (r * short)] (hm : 1 ≤ u * v)
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : (r * short).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (r * short)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      if u * v ≡ canonicalPrimeResidue A U e aux (r * short) a haux hmain
        [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short))]
      then ‖retainedRootWFWeight A U e lam f aux r haux a‖ else 0) =
      ‖rootColumnCoefficient A U e lam f short u v aux r‖ := by
  let P := fun a => u * v ≡ canonicalPrimeResidue A U e aux (r * short) a haux hmain
    [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short))]
  have hn := typeIIShared_norm_sum_single_gate (retainedAuxiliaryRoots A e aux) P
    (fun a ha b hb hma hmb => typeIIShared_canonical_root_unique A U e aux (r * short) (u * v)
      hm haux hmain hslope a ha b hb hma hmb) (retainedRootWFWeight A U e lam f aux r haux)
  calc
    _ = ‖∑ a ∈ retainedAuxiliaryRoots A e aux,
        if P a then retainedRootWFWeight A U e lam f aux r haux a else 0‖ := by
      convert hn using 1 <;> congr
      all_goals
        funext a
        dsimp only [P]
        split_ifs <;> rfl
    _ = _ := by
      congr 1
      rw [rootColumnCoefficient_canonical A U e lam f short u v aux r hm haux haux0 hmain hslope]
      apply sum_congr rfl
      intro a ha
      dsimp only [P, retainedRootWFWeight]
      split_ifs <;> simp only [mul_one, mul_zero]

end
end Erdos287.PairPrimeMoment
