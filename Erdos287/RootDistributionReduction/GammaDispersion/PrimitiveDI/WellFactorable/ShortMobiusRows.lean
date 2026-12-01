import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusProduct
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortMobiusCutoff_eq_interval (B s r : ℕ) (hr : 0 < r) :
    sharedShortMobiusCutoff B s r =
      ∑ ℓ ∈ Icc 1 B, if ℓ ∣ r then (ArithmeticFunction.moebius ℓ : ℂ) * (if ℓ ∣ s then 1 else 0) else 0 := by
  have hf : (Nat.gcd s r).divisors.filter (fun ℓ ↦ ℓ ≤ B) =
      (Icc 1 B).filter (fun ℓ ↦ ℓ ∣ r ∧ ℓ ∣ s) := by
    ext ℓ
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hℓ, hB⟩
      have hd := (Nat.mem_divisors.mp hℓ).1
      exact ⟨⟨Nat.pos_of_mem_divisors hℓ, hB⟩, hd.trans (Nat.gcd_dvd_right s r), hd.trans (Nat.gcd_dvd_left s r)⟩
    · rintro ⟨⟨hℓ, hB⟩, hrℓ, hsℓ⟩
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hsℓ hrℓ, (Nat.gcd_pos_of_pos_right s hr).ne'⟩, hB⟩
  unfold sharedShortMobiusCutoff
  rw [hf, sum_filter]
  apply sum_congr rfl
  intro ℓ hℓ
  by_cases hrℓ : ℓ ∣ r <;> by_cases hsℓ : ℓ ∣ s <;>
    simp only [hrℓ, hsℓ, and_true, and_false, true_and, false_and, ite_true, ite_false, mul_one, mul_zero]

theorem sharedShort_divisor_iff_progression {s m n t ℓ : ℕ} (ht : 0 < t)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) : ℓ ∣ s ↔ n ≡ m [MOD t * ℓ] := by
  have hnm : n ≤ m := by exact_mod_cast (show (n : ℤ) ≤ m by nlinarith)
  have hnat : m - n = s * t := by
    have hh : ((m - n : ℕ) : ℤ) = ((s * t : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hnm]
      push_cast
      exact hgap
    exact_mod_cast hh
  rw [Nat.modEq_iff_dvd' hnm, hnat, Nat.mul_comm s t, Nat.mul_dvd_mul_iff_left ht]

theorem sharedShortMobiusCutoff_row (N H : Finset ℕ) (B r m t : ℕ) (hr : 0 < r) (ht : 0 < t)
    (s : ℕ → ℕ) (hgap : ∀ n ∈ N, (m : ℤ) - n = (s n : ℤ) * t) (F : ℕ × ℕ → ℂ) :
    (∑ nh ∈ N ×ˢ H, sharedShortMobiusCutoff B (s nh.1) r * F nh) =
      ∑ ℓ ∈ Icc 1 B, if ℓ ∣ r then (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑ nh ∈ sharedShortCompatibleCarrier N H (t * ℓ) m, F nh else 0 := by
  simp_rw [sharedShortMobiusCutoff_eq_interval B _ r hr]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ℓ hℓ
  by_cases hdiv : ℓ ∣ r
  · simp only [ite_eq_left hdiv]
    unfold sharedShortCompatibleCarrier
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro nh hnh
    have hh := sharedShort_divisor_iff_progression (ℓ := ℓ) ht (hgap nh.1 (mem_product.mp hnh).1)
    simp only [hh]
    split_ifs <;> ring
  · simp only [ite_eq_right hdiv, zero_mul, sum_const_zero]

end

end Erdos287.PairPrimeMoment
