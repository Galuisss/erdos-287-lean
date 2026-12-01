import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioAbel
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

theorem coprime_indicator_moebius {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    (if n.Coprime r then (1 : ℂ) else 0) =
      ∑ d ∈ r.divisors, if d ∣ n then (μ d : ℂ) else 0 := by
  have hg : r.gcd n ≠ 0 := Nat.gcd_ne_zero_left hr
  have hfilter : r.divisors.filter (fun d ↦ d ∣ n) = (r.gcd n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdr, _⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdr hdn, hg⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨dvd_trans hd (Nat.gcd_dvd_left r n), hr⟩, dvd_trans hd (Nat.gcd_dvd_right r n)⟩
  rw [← sum_filter, hfilter]
  have hm : (∑ d ∈ (r.gcd n).divisors, (μ d : ℂ)) =
      if r.gcd n = 1 then 1 else 0 := by
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply] using
        congrArg (fun f : ArithmeticFunction ℂ ↦ f (r.gcd n))
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [hm]
  congr 1
  exact propext Nat.coprime_comm

def divisorMaskedCoefficient (B d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Coprime B ∧ d ∣ n then a n else 0

/-- Fixing the divisor label removes the varying WF modulus from the left ratio column. -/
theorem coprime_coefficient_moebius (B : ℕ) {r : ℕ} (hr : r ≠ 0) (a : ℕ → ℂ) (n : ℕ) :
    (if n.Coprime (B * r) then a n else 0) =
      ∑ d ∈ r.divisors, (μ d : ℂ) * divisorMaskedCoefficient B d a n := by
  by_cases hnB : n.Coprime B
  · have he : (if n.Coprime (B * r) then a n else 0) =
        (if n.Coprime r then (1 : ℂ) else 0) * a n := by
      by_cases hnr : n.Coprime r
      · simp only [ite_eq_left (hnB.mul_right hnr), ite_eq_left hnr, one_mul]
      · have hnp : ¬n.Coprime (B * r) := fun h ↦ hnr (h.of_dvd_right (dvd_mul_left r B))
        simp only [ite_eq_right hnp, ite_eq_right hnr, zero_mul]
    rw [he, coprime_indicator_moebius hr n, sum_mul]
    apply sum_congr rfl
    intro d hd
    unfold divisorMaskedCoefficient
    by_cases hdn : d ∣ n <;> simp [hnB, hdn]
  · have hnp : ¬n.Coprime (B * r) := fun h ↦ hnB (h.of_dvd_right (dvd_mul_right B r))
    simp only [ite_eq_right hnp, divisorMaskedCoefficient, hnB, false_and, ite_false, mul_zero, sum_const_zero]

theorem ratioError_sum_left {ι : Type*} (D : Finset ι) (s t : Finset ℕ)
    (c : ι → ℂ) (a : ι → ℕ → ℂ) (b : ℕ → ℂ) (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError s t (fun n ↦ ∑ d ∈ D, c d * a d n) b q ρ =
      ∑ d ∈ D, c d * ratioError s t (a d) b q ρ := by
  simp_rw [ratioError_eq_kernel]
  simp only [sum_mul, mul_sum]
  conv_lhs => arg 2; ext m; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem ratioError_coprime_moebius (s t : Finset ℕ) (B : ℕ) {r : ℕ} (hr : r ≠ 0)
    (a b : ℕ → ℂ) (q : ℕ) (ρ : (ZMod q)ˣ) :
    ratioError s t (fun n ↦ if n.Coprime (B * r) then a n else 0) b q ρ =
      ∑ d ∈ r.divisors, (μ d : ℂ) *
        ratioError s t (divisorMaskedCoefficient B d a) b q ρ := by
  simp_rw [coprime_coefficient_moebius B hr a]
  exact ratioError_sum_left r.divisors s t (fun d ↦ (μ d : ℂ))
    (fun d ↦ divisorMaskedCoefficient B d a) b q ρ

end

end Erdos287.PairPrimeMoment
