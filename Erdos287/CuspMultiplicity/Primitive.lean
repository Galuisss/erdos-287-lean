module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Tactic

@[expose] public section

namespace Erdos287.CuspMultiplicity

/-- The representative of an integer bottom row modulo simultaneous negation. -/
def PositiveRow (r : ℤ × ℤ) : Prop := 0 < r.1 ∨ r.1 = 0 ∧ 0 < r.2

theorem PositiveRow.first_nonneg {r : ℤ × ℤ} (h : PositiveRow r) : 0 ≤ r.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

/-- Parallel primitive bottom rows with the same sign convention coincide. -/
theorem eq_of_primitive_det_eq_zero {p q : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2)
    (hp0 : PositiveRow p) (hq0 : PositiveRow q)
    (hdet : p.1 * q.2 - p.2 * q.1 = 0) : p = q := by
  obtain ⟨a, b, hab⟩ := hp
  let k := a * q.1 + b * q.2
  have hc : q.1 = k * p.1 := by
    dsimp [k]
    linear_combination -q.1 * hab - b * hdet
  have hd : q.2 = k * p.2 := by
    dsimp [k]
    linear_combination -q.2 * hab + a * hdet
  obtain ⟨a', b', hab'⟩ := hq
  have hk : k * (a' * p.1 + b' * p.2) = 1 := by
    rw [hc, hd] at hab'
    nlinarith [hab']
  have hkabs : |k| = 1 := Int.isUnit_iff_abs_eq.mp (IsUnit.of_mul_eq_one _ hk)
  have hkcases : k = 1 ∨ k = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hkabs
  rcases hkcases with hk | hk
  · apply Prod.ext <;> simp_all
  · rcases hp0 with hp0 | ⟨hpc, hpd⟩
    · have := hq0.first_nonneg
      rw [hk] at hc
      omega
    · rcases hq0 with hqc | ⟨hqc, hqd⟩ <;> simp_all; omega

/-- A nonzero integer multiple of a positive integer has at least that size. -/
theorem le_abs_of_dvd {l n : ℤ} (hl : 0 < l) (hn : n ≠ 0) (hdiv : l ∣ n) :
    l ≤ |n| := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : k ≠ 0 := by intro h; simp [h] at hn
  rw [abs_mul, abs_of_pos hl]
  have : 1 ≤ |k| := by have := abs_pos.mpr hk; omega
  nlinarith

end Erdos287.CuspMultiplicity
