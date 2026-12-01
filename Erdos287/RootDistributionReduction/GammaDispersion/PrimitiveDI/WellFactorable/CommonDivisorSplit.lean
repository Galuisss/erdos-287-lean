import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedCommonLeft (d m : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ p ∣ m), p ^ d.factorization p

def sharedCommonRight (d m : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ ¬p ∣ m), p ^ d.factorization p

theorem sharedCommonLeft_mul_right (d m : ℕ) (hd : d ≠ 0) :
    sharedCommonLeft d m * sharedCommonRight d m = d := by
  rw [sharedCommonLeft, sharedCommonRight, prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hd).symm

theorem sharedCommonLeft_pos (d m : ℕ) : 0 < sharedCommonLeft d m := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem sharedCommonRight_pos (d m : ℕ) : 0 < sharedCommonRight d m := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem sharedCommonLeft_dvd (d m : ℕ) (hd : d ≠ 0) : sharedCommonLeft d m ∣ d :=
  ⟨sharedCommonRight d m, (sharedCommonLeft_mul_right d m hd).symm⟩

theorem sharedCommonRight_dvd (d m : ℕ) (hd : d ≠ 0) : sharedCommonRight d m ∣ d :=
  ⟨sharedCommonLeft d m, by rw [mul_comm]; exact (sharedCommonLeft_mul_right d m hd).symm⟩

theorem sharedCommonRight_coprime (d m : ℕ) : (sharedCommonRight d m).Coprime m := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact ((Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
    (mem_filter.mp hp).2).pow_left _

theorem sharedCommonLeft_coprime_of_coprime (d m n : ℕ) (hmn : m.Coprime n) :
    (sharedCommonLeft d m).Coprime n := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact (hmn.of_dvd_left (mem_filter.mp hp).2).pow_left _

theorem sharedCommonLeft_coprime_right (d m : ℕ) :
    (sharedCommonLeft d m).Coprime (sharedCommonRight d m) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  have hpq : p ≠ q := by
    intro he
    exact (mem_filter.mp hq).2 (he ▸ (mem_filter.mp hp).2)
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hpq).pow _ _

theorem sharedCommonDivisor_gap {d s m n t : ℕ} (hd : 0 < d)
    (hdm : d ∣ m) (hdn : d ∣ n) (hds : d.Coprime s)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) :
    d ∣ t ∧ ((m / d : ℕ) : ℤ) - (n / d : ℕ) = (s : ℤ) * (t / d : ℕ) := by
  have hmn : n ≤ m := by exact_mod_cast (show (n : ℤ) ≤ m by nlinarith)
  have hnat : m - n = s * t := by
    have hh : ((m - n : ℕ) : ℤ) = ((s * t : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hmn]
      push_cast
      exact hgap
    exact_mod_cast hh
  have hdt : d ∣ t := hds.dvd_of_dvd_mul_left (hnat ▸ Nat.dvd_sub hdm hdn)
  refine ⟨hdt, ?_⟩
  have hm : (m : ℤ) = (d : ℤ) * (m / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdm).symm
  have hn : (n : ℤ) = (d : ℤ) * (n / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  have ht : (t : ℤ) = (d : ℤ) * (t / d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hdt).symm
  rw [hm, hn, ht] at hgap
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply mul_left_cancel₀ hdZ
  calc
    (d : ℤ) * (((m / d : ℕ) : ℤ) - ((n / d : ℕ) : ℤ)) =
        (d : ℤ) * (m / d : ℕ) - (d : ℤ) * (n / d : ℕ) := by ring
    _ = (s : ℤ) * ((d : ℤ) * (t / d : ℕ)) := hgap
    _ = (d : ℤ) * ((s : ℤ) * (t / d : ℕ)) := by ring

end

end Erdos287.PairPrimeMoment
