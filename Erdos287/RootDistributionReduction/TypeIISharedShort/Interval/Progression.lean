module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Clipped
public import Mathlib.Order.MinMax
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIIShared_two_product_intervals {r₁ r₂ s L₁ L₂ R₁ R₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (L₁ < r₁ * s ∧ r₁ * s ≤ R₁) ∧ (L₂ < r₂ * s ∧ r₂ * s ≤ R₂) ↔
      max (L₁ / r₁ + 1) (L₂ / r₂ + 1) ≤ s ∧ s ≤ min (R₁ / r₁) (R₂ / r₂) := by
  simp only [max_le_iff, le_min_iff, Nat.add_one_le_iff,
    Nat.div_lt_iff_lt_mul hr₁, Nat.div_lt_iff_lt_mul hr₂,
    Nat.le_div_iff_mul_le hr₁, Nat.le_div_iff_mul_le hr₂, Nat.mul_comm s]
  omega

theorem typeIIShared_progression_interval {m n t s lo hi : ℕ}
    (ht : 0 < t) (hgap : (m : ℤ) - n = (t : ℤ) * s) :
    (lo ≤ s ∧ s ≤ hi) ↔
      (m : ℤ) - (t : ℤ) * hi ≤ n ∧ (n : ℤ) < (m : ℤ) - (t : ℤ) * lo + 1 := by
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht
  constructor
  · intro hs
    have hlo : (t : ℤ) * lo ≤ (t : ℤ) * s := by exact_mod_cast Nat.mul_le_mul_left t hs.1
    have hhi : (t : ℤ) * s ≤ (t : ℤ) * hi := by exact_mod_cast Nat.mul_le_mul_left t hs.2
    omega
  · intro hn
    have hlo : (t : ℤ) * lo ≤ (t : ℤ) * s := by omega
    have hhi : (t : ℤ) * s ≤ (t : ℤ) * hi := by omega
    constructor
    · have hlo' : (lo : ℤ) * t ≤ (s : ℤ) * t := by simpa only [mul_comm] using hlo
      have hl : (lo : ℤ) ≤ s := (mul_le_mul_iff_left₀ htZ).mp hlo'
      exact_mod_cast hl
    · have hhi' : (s : ℤ) * t ≤ (hi : ℤ) * t := by simpa only [mul_comm] using hhi
      have hh : (s : ℤ) ≤ hi := (mul_le_mul_iff_left₀ htZ).mp hhi'
      exact_mod_cast hh

theorem typeIIShared_two_gates_progression {m n t s S r₁ r₂ L₁ L₂ R₁ R₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) (hS : 0 < S)
    (hgap : (m : ℤ) - n = (t : ℤ) * s) :
    ((L₁ < r₁ * s ∧ r₁ * s ≤ R₁) ∧ (L₂ < r₂ * s ∧ r₂ * s ≤ R₂)) ∧ (S ≤ s ∧ s < 2 * S) ↔
      (m : ℤ) - (t : ℤ) * ((min (min (R₁ / r₁) (R₂ / r₂)) (2 * S - 1) : ℕ) : ℤ) ≤ n ∧
        (n : ℤ) < (m : ℤ) - (t : ℤ) * ((max (max (L₁ / r₁ + 1) (L₂ / r₂ + 1)) S : ℕ) : ℤ) + 1 := by
  rw [typeIIShared_two_product_intervals hr₁ hr₂,
    ← typeIIShared_progression_interval ht hgap]
  simp only [max_le_iff, le_min_iff]
  omega

end Erdos287.PairPrimeMoment
