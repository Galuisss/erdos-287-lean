import Erdos287.RootDistributionReduction.CanonicalPsiError
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

theorem psiProgression_sub_eq_Ioc (q : ℕ) (a : ZMod q) {L R : ℕ} (hLR : L ≤ R) :
    psiProgression R q a - psiProgression L q a =
      ∑ m ∈ Ioc L R, if a = (m : ZMod q) then ArithmeticFunction.vonMangoldt m else 0 := by
  classical
  have heq (t : ℕ) : Icc 1 t = Ioc 0 t := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hs := sum_Ioc_consecutive
    (fun m : ℕ ↦ if a = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) (Nat.zero_le L) hLR
  have hpsi (t : ℕ) : psiProgression t q a =
      ∑ m ∈ Ioc 0 t, if a = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0 := by
    unfold psiProgression
    rw [heq t]
    apply sum_congr rfl
    intro m hm
    by_cases h : a = (m : ZMod q) <;> simp only [h, ite_true, ite_false]
  rw [hpsi R, hpsi L]
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hs) |>.symm

def canonicalRootClassPsiWindow {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux)) (L R : ℕ) : ℝ :=
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  ∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a hcop *
    ((∑ m ∈ Ioc L R, if (canonicalPrimeResidue A U e aux q a hcop hmain : ZMod Q) = (m : ZMod Q)
      then ArithmeticFunction.vonMangoldt m else 0) - ((R : ℝ) - L) / (Q.totient : ℝ))

theorem canonicalRootClassPsiWindow_eq_sub {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) [NeZero q]
    (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux)) (L R : ℕ) (hLR : L ≤ R) :
    canonicalRootClassPsiWindow A U e lam aux q hcop hmain L R =
      canonicalRootClassPsiError A U e lam aux q hcop hmain R -
        canonicalRootClassPsiError A U e lam aux q hcop hmain L := by
  classical
  unfold canonicalRootClassPsiWindow canonicalRootClassPsiError
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [Nat.floor_natCast, Nat.floor_natCast, ← psiProgression_sub_eq_Ioc _ _ hLR]
  ring

end

end Erdos287.PairPrimeMoment
