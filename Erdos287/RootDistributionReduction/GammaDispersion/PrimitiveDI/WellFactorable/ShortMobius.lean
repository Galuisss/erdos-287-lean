import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical ArithmeticFunction.zeta

theorem sharedShort_coprime_moebius (s r : ℕ) :
    (∑ ℓ ∈ (Nat.gcd s r).divisors, (ArithmeticFunction.moebius ℓ : ℂ)) =
      if s.Coprime r then 1 else 0 := by
  have he := congrArg (fun f : ArithmeticFunction ℤ ↦ f (Nat.gcd s r))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at he
  have hc := congrArg (fun z : ℤ ↦ (z : ℂ)) he
  simpa only [Int.cast_sum, apply_ite, Int.cast_one, Int.cast_zero, Nat.coprime_iff_gcd_eq_one] using hc

def sharedShortMobiusCutoff (B s r : ℕ) : ℂ :=
  ∑ ℓ ∈ (Nat.gcd s r).divisors with ℓ ≤ B, (ArithmeticFunction.moebius ℓ : ℂ)

theorem sharedShortMobiusCutoff_eq (B s r : ℕ) (hg : Nat.gcd s r ≤ B) :
    sharedShortMobiusCutoff B s r = if s.Coprime r then 1 else 0 := by
  rw [sharedShortMobiusCutoff]
  have hf : (Nat.gcd s r).divisors.filter (fun ℓ ↦ ℓ ≤ B) = (Nat.gcd s r).divisors := by
    apply filter_eq_self.mpr
    intro ℓ hℓ
    have hh := Nat.mem_divisors.mp hℓ
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2) hh.1).trans hg
  rw [hf, sharedShort_coprime_moebius]

theorem sharedShort_moebius_norm_le (ℓ : ℕ) : ‖(ArithmeticFunction.moebius ℓ : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or ℓ with h | h | h <;> rw [h] <;> norm_num

theorem sharedShortMobiusCutoff_norm_le (B s r : ℕ) (hr : 0 < r) :
    ‖sharedShortMobiusCutoff B s r‖ ≤ (r.divisors.card : ℝ) := by
  unfold sharedShortMobiusCutoff
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ℓ ∈ (Nat.gcd s r).divisors.filter (fun ℓ ↦ ℓ ≤ B), (1 : ℝ) :=
      sum_le_sum fun ℓ hℓ ↦ sharedShort_moebius_norm_le ℓ
    _ = (((Nat.gcd s r).divisors.filter (fun ℓ ↦ ℓ ≤ B)).card : ℝ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (r.divisors.card : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro ℓ hℓ
      have hd := (Nat.mem_divisors.mp (mem_filter.mp hℓ).1).1
      exact Nat.mem_divisors.mpr ⟨hd.trans (Nat.gcd_dvd_right s r), hr.ne'⟩

def sharedShortMobiusRemainder (B s r : ℕ) : ℂ :=
  (if s.Coprime r then 1 else 0) - sharedShortMobiusCutoff B s r

theorem sharedShortMobiusRemainder_zero (B s r : ℕ) (hg : Nat.gcd s r ≤ B) :
    sharedShortMobiusRemainder B s r = 0 := by
  rw [sharedShortMobiusRemainder, sharedShortMobiusCutoff_eq B s r hg, sub_self]

theorem sharedShortMobiusRemainder_bad_support (B s r : ℕ) :
    sharedShortMobiusRemainder B s r = if B < Nat.gcd s r then sharedShortMobiusRemainder B s r else 0 := by
  by_cases h : B < Nat.gcd s r
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, sharedShortMobiusRemainder_zero B s r (Nat.le_of_not_gt h)]

theorem sharedShortMobiusRemainder_norm_le (B s r : ℕ) (hr : 0 < r) :
    ‖sharedShortMobiusRemainder B s r‖ ≤ 2 * (r.divisors.card : ℝ) := by
  have hcard : (1 : ℝ) ≤ r.divisors.card := by
    have hh : 0 < r.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr.ne'⟩
    exact_mod_cast Nat.succ_le_of_lt hh
  have hi : ‖(if s.Coprime r then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> norm_num
  exact (norm_sub_le _ _).trans ((add_le_add hi (sharedShortMobiusCutoff_norm_le B s r hr)).trans (by linarith))

theorem sharedShort_gcd_product_le (s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Nat.gcd s (r₁ * r₂) ≤ Nat.gcd s r₁ * Nat.gcd s r₂ := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right s hr₁) (Nat.gcd_pos_of_pos_right s hr₂))
  simpa only [gcd_eq_nat_gcd] using gcd_mul_dvd_mul_gcd s r₁ r₂

theorem sharedShortMobiusRemainder_product_zero (B s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hg₁ : Nat.gcd s r₁ ≤ B) (hg₂ : Nat.gcd s r₂ ≤ B) :
    sharedShortMobiusRemainder (B * B) s (r₁ * r₂) = 0 := by
  apply sharedShortMobiusRemainder_zero
  exact (sharedShort_gcd_product_le s r₁ r₂ hr₁ hr₂).trans (Nat.mul_le_mul hg₁ hg₂)

end

end Erdos287.PairPrimeMoment
