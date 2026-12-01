module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

lemma least_nonzero_not_dvd_of_recurrence {R : Type*} [Semiring R]
    (a : ℕ → R) (χ : R) (p n₀ : ℕ) (hp : 1 < p) (hn₀ : 0 < n₀)
    (ha : a n₀ ≠ 0) (hsmall : ∀ m < n₀, a m = 0)
    (hr : ∀ m, 0 < m → χ * a m = a (p * m) + if p ∣ m then a (m / p) else 0) :
    ¬p ∣ n₀ := by
  intro hdiv
  have hm : 0 < n₀ / p := Nat.div_pos (Nat.le_of_dvd hn₀ hdiv) (by omega)
  have hmlt : n₀ / p < n₀ := Nat.div_lt_self hn₀ hp
  have hmdiv : n₀ / p / p < n₀ := (Nat.div_le_self _ _).trans_lt hmlt
  have he := hr (n₀ / p) hm
  rw [Nat.mul_div_cancel' hdiv, hsmall _ hmlt, hsmall _ hmdiv] at he
  simp only [mul_zero, ite_self, add_zero] at he
  exact ha he.symm

end Erdos287.SpectralGap.Hecke
