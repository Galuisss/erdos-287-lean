import Erdos287.RootDistributionReduction.RetainedRootLabels
import Erdos287.RootDistributionReduction.TypeIIFixedArithmetic
import Erdos287.TypeIIDeletions.RootCount
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions

theorem unitAffineRoots_mem_native {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (q : ℕ) [NeZero q] (a : ZMod q) :
    a ∈ unitAffineRoots J A B q ↔ a ∈ (univ : Finset (ZMod q)) ∧ IsUnit a ∧
      ∏ j ∈ J, ((A j : ZMod q) * a + (B j : ZMod q)) = 0 := by
  letI : DecidableEq (ZMod q) := ZMod.decidableEq q
  exact mem_filter

theorem retained_root_isUnit {k m n q a : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (hq : q ∣ ∏ l, A.primeForm (e (.inr l)) a) : IsUnit (a : ZMod q) := by
  have hform (l : Fin n) : (A.primeForm (e (.inr l)) a).Coprime a := by
    have hh := (Nat.coprime_mul_left_add_left 1 a (A.primeSlopes (e (.inr l)))).mpr (Nat.coprime_one_left a)
    simpa only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.mul_comm] using hh
  have hcop := (Nat.Coprime.prod_left (fun l hl ↦ hform l)).of_dvd_left hq
  exact (ZMod.isUnit_iff_coprime a q).mpr hcop.symm

theorem retainedAuxiliaryRoots_unitAffine {k m n q a : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) [NeZero q] (ha : a ∈ retainedAuxiliaryRoots A e q) :
    (a : ZMod q) ∈ unitAffineRoots univ (fun l ↦ A.primeSlopes (e (.inr l))) (fun _ ↦ 1) q := by
  classical
  have hroot := (mem_filter.mp ha).2
  refine (unitAffineRoots_mem_native _ _ _ q _).mpr ⟨mem_univ _, retained_root_isUnit A e hroot, ?_⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hroot
  simpa only [Nat.cast_prod, IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.cast_one] using hcast

theorem retainedAuxiliaryRoots_card {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (q : ℕ) (hq : Squarefree q)
    (hcop : q.Coprime (preSieveModulus U A.modulus)) :
    (retainedAuxiliaryRoots A e q).card ≤ n ^ omega q := by
  classical
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hslope (l : Fin n) : (A.primeSlopes (e (.inr l))).Coprime q :=
    coprime_of_prime_support hcop (fun p hp hpl ↦ dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp
      (hpl.trans (A.primeSlopes_dvd_modulus (e (.inr l)))))
  have hcard : (retainedAuxiliaryRoots A e q).card ≤
      (unitAffineRoots univ (fun l ↦ A.primeSlopes (e (.inr l))) (fun _ ↦ 1) q).card := by
    apply card_le_card_of_injOn (fun a : ℕ ↦ (a : ZMod q))
    · exact fun a ha ↦ retainedAuxiliaryRoots_unitAffine A e ha
    · intro a ha b hb heq
      have haLt := mem_range.mp (mem_filter.mp ha).1
      have hbLt := mem_range.mp (mem_filter.mp hb).1
      have hh := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt] using hh
  exact hcard.trans (by
    simpa only [card_univ, Fintype.card_fin] using
      unitAffineRoots_squarefree_card (univ : Finset (Fin n)) (fun l ↦ A.primeSlopes (e (.inr l))) (fun _ ↦ 1) q hq (fun l hl ↦ hslope l))

theorem retainedRootCoefficient_l1 {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ) (hq : Squarefree q)
    (hcop : q.Coprime (preSieveModulus U A.modulus)) (hlam : ∀ d, |lam d| ≤ 1) :
    (∑ a ∈ retainedAuxiliaryRoots A e q, |retainedRootCoefficient A U e lam q a hcop|) ≤
      (n : ℝ) ^ omega q * (q.divisors.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _a ∈ retainedAuxiliaryRoots A e q, (q.divisors.card : ℝ) ^ 2 :=
      sum_le_sum (fun a ha ↦ retainedRootCoefficient_abs_le A U e lam q a hcop hq.ne_zero hlam)
    _ = (retainedAuxiliaryRoots A e q).card * (q.divisors.card : ℝ) ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast retainedAuxiliaryRoots_card A U e q hq hcop) (by positivity)

theorem root_count_divisor_power {n q H : ℕ} (hn : n ≤ 2 ^ H) (hq : q ≠ 0) :
    n ^ omega q ≤ q.divisors.card ^ H := by
  calc
    _ ≤ (2 ^ H) ^ omega q := Nat.pow_le_pow_left hn _
    _ = (2 ^ omega q) ^ H := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_omega_le_divisors q hq) H

attribute [local irreducible] sieveDimension M26

private theorem dimension_le_two_pow_rootOrder_of_exp {e H : ℕ} (he : e + 5 ≤ H) :
    26 * 2 ^ e ≤ 2 ^ H := by
  calc
    _ ≤ 2 ^ 5 * 2 ^ e := Nat.mul_le_mul_right (2 ^ e) (by norm_num : 26 ≤ 2 ^ 5)
    _ = 2 ^ (5 + e) := (pow_add 2 5 e).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem sieveDimension_le_two_pow_rootOrder : sieveDimension ≤ 2 ^ (10 ^ 18) := by
  delta sieveDimension
  exact dimension_le_two_pow_rootOrder_of_exp (by norm_num : 16000000 + 5 ≤ 10 ^ 18)

theorem actual_retainedRootCoefficient_l1_M26 {m n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q : ℕ) (hq : Squarefree q) (hcop : q.Coprime (preSieveModulus U A.modulus))
    (hqN : (q : ℝ) ≤ N ^ (2 * sieveDelta)) :
    (∑ a ∈ retainedAuxiliaryRoots A e q,
      |retainedRootCoefficient A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q a hcop|) ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  have hn : n ≤ sieveDimension := by
    have hh := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  have hroots := root_count_divisor_power (hn.trans sieveDimension_le_two_pow_rootOrder) hq.ne_zero
  have hmass := retainedRootCoefficient_l1 A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q hq hcop
    (abs_sieveMarkedCoefficients_le_one e N _)
  have hmass' : (∑ a ∈ retainedAuxiliaryRoots A e q,
      |retainedRootCoefficient A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q a hcop|) ≤
      (q.divisors.card : ℝ) ^ (10 ^ 18 + 2) := by
    apply hmass.trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hroots) (by positivity)
  have hqcube : (q : ℝ) ≤ N ^ (3 : ℕ) := hqN.trans
    ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [sieveDelta])).trans_eq (Real.rpow_natCast N 3))
  have hJ : 10 ^ 18 + 2 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 10 ^ 18 + 2 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  exact hmass'.trans (divisor_pow_le_tiny_rpow_M26 hN (Nat.pos_of_ne_zero hq.ne_zero) hqcube hJ)

end

end Erdos287.PairPrimeMoment
