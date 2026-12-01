import Erdos287.ClassicalDI.SharedShort.NativeScales.Basic

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset
open scoped Classical

/-- An injective label dictionary counts both original label coordinates exactly. -/
theorem pair_card_le_window {ι : Type*} [DecidableEq ι]
    (Ps : Finset (ι × ι)) (coord : ι → ℕ × ℕ) (hinj : Function.Injective coord)
    (Q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ p ∈ Ps, ∀ l ∈ ({p.1, p.2} : Finset ι),
      Q ≤ (coord l).1 ∧ (coord l).1 < 2 * Q ∧
        0 < (coord l).2 ∧ ((coord l).2 : ℝ) ≤ 2 * R) :
    (Ps.card : ℝ) ≤ 4 * (Q : ℝ) ^ 2 * R ^ 2 := by
  let B := Ico Q (2 * Q) ×ˢ Icc 1 ⌊2 * R⌋₊
  let f := fun p : ι × ι => (coord p.1, coord p.2)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  have hsub : Ps.image f ⊆ B ×ˢ B := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    have hmem (l : ι) (hl : l ∈ ({q.1, q.2} : Finset ι)) : coord l ∈ B := by
      obtain ⟨ha, hb, hr, hR'⟩ := hsupport q hq l hl
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨ha, hb⟩,
        mem_Icc.mpr ⟨hr, Nat.le_floor hR'⟩⟩
    exact mem_product.mpr ⟨hmem q.1 (by simp), hmem q.2 (by simp)⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hf] at hcard
  have hB : (B.card : ℝ) = (Q : ℝ) * ⌊2 * R⌋₊ := by
    have hq : 2 * Q - Q = Q := by omega
    simp only [B, card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel, hq,
      Nat.cast_mul]
  have hfloor : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
  calc
    _ ≤ ((B ×ˢ B).card : ℝ) := by exact_mod_cast hcard
    _ = ((Q : ℝ) * ⌊2 * R⌋₊) ^ 2 := by rw [card_product, Nat.cast_mul, hB]; ring
    _ ≤ ((Q : ℝ) * (2 * R)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg Q)) 2
    _ = _ := by ring

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
