import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! The deterministic two-capacity grouping of the upper endpoints in each Rosser box. -/

namespace Erdos287.FactorableUpper

def capacityBudget (D c : ℝ) : List ℝ → Prop
  | [] => True
  | u :: us => c * u ^ 2 ≤ D ∧ capacityBudget D (c * u) us

theorem capacityBudget_iff_prefix (D c : ℝ) (us : List ℝ) :
    capacityBudget D c us ↔
      ∀ i (hi : i < us.length), c * (us.take i).prod * us[i] ^ 2 ≤ D := by
  induction us generalizing c with
  | nil => simp [capacityBudget]
  | cons u us ih =>
    constructor
    · rintro ⟨hhead, htail⟩ i hi
      cases i with
      | zero => simpa using hhead
      | succ i =>
        have ht := (ih (c * u)).mp htail i (by simpa using hi)
        simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using ht
    · intro h
      refine ⟨?_, ?_⟩
      · have hz := h 0 (by simp)
        change c * 1 * u ^ 2 ≤ D at hz
        simpa only [mul_one] using hz
      apply (ih (c * u)).mpr
      intro i hi
      have ht := h (i + 1) (by simpa using hi)
      simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using ht

theorem capacityBudget_scale {D c s : ℝ} (hs : 0 ≤ s) {us : List ℝ}
    (h : capacityBudget D c us) : capacityBudget (s * D) (s * c) us := by
  induction us generalizing c with
  | nil => trivial
  | cons u us ih =>
    obtain ⟨hhead, htail⟩ := h
    constructor
    · have hm := mul_le_mul_of_nonneg_left hhead hs
      convert hm using 1 <;> ring
    · have ht := ih htail
      convert ht using 1 <;> ring

private theorem partition_aux {α : Type*} (B : α → ℝ) (us : List α) (X Y a b : ℝ)
    (hus : ∀ u ∈ us, 0 < B u) (ha : 0 < a) (hb : 0 < b) (haX : a ≤ X) (hbY : b ≤ Y)
    (hbudget : capacityBudget (X * Y) (a * b) (us.map B)) :
    ∃ left right : List α, (left ++ right).Perm us ∧
      a * (left.map B).prod ≤ X ∧ b * (right.map B).prod ≤ Y := by
  induction us generalizing a b with
  | nil => exact ⟨[], [], by simp, by simpa using haX, by simpa using hbY⟩
  | cons u us ih =>
    have hu : 0 < B u := hus u (by simp)
    have hut : ∀ v ∈ us, 0 < B v := fun v hv => hus v (by simp [hv])
    obtain ⟨hhead, htail⟩ := hbudget
    by_cases hleft : a * B u ≤ X
    · have hrest : capacityBudget (X * Y) ((a * B u) * b) (us.map B) := by
        convert htail using 1 <;> ring
      obtain ⟨left, right, hperm, hl, hr⟩ := ih (a * B u) b hut (mul_pos ha hu) hb hleft hbY hrest
      refine ⟨u :: left, right, by simpa using hperm.cons u, ?_, hr⟩
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using hl
    · have hright : b * B u ≤ Y := by
        by_contra h
        have hX : X < a * B u := lt_of_not_ge hleft
        have hY : Y < b * B u := lt_of_not_ge h
        have hp : X * Y < (a * B u) * (b * B u) :=
          mul_lt_mul hX hY.le (hb.trans_le hbY) (mul_pos ha hu).le
        nlinarith
      have hrest : capacityBudget (X * Y) (a * (b * B u)) (us.map B) := by
        convert htail using 1 <;> ring
      obtain ⟨left, right, hperm, hl, hr⟩ := ih a (b * B u) hut ha (mul_pos hb hu) haX hright hrest
      refine ⟨left, u :: right, List.perm_middle.trans (hperm.cons u), hl, ?_⟩
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using hr

theorem exists_labeled_capacity_partition {α : Type*} (B : α → ℝ) (us : List α) {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hus : ∀ u ∈ us, 0 < B u)
    (hbudget : capacityBudget (X * Y) 1 (us.map B)) :
    ∃ left right : List α, (left ++ right).Perm us ∧
      (left.map B).prod ≤ X ∧ (right.map B).prod ≤ Y := by
  simpa using partition_aux B us X Y 1 1 hus (by norm_num) (by norm_num) hX hY
    (by simpa using hbudget)

theorem exists_capacity_partition (us : List ℝ) {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hus : ∀ u ∈ us, 0 < u)
    (hbudget : capacityBudget (X * Y) 1 us) :
    ∃ left right : List ℝ, (left ++ right).Perm us ∧ left.prod ≤ X ∧ right.prod ≤ Y := by
  simpa using partition_aux id us X Y 1 1 hus (by norm_num) (by norm_num) hX hY
    (by simpa using hbudget)

theorem exists_capacity_partition_of_prefix (us : List ℝ) {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hus : ∀ u ∈ us, 0 < u)
    (hprefix : ∀ i (hi : i < us.length), (us.take i).prod * us[i] ^ 2 ≤ X * Y) :
    ∃ left right : List ℝ, (left ++ right).Perm us ∧ left.prod ≤ X ∧ right.prod ≤ Y := by
  apply exists_capacity_partition us hX hY hus
  exact (capacityBudget_iff_prefix _ _ _).mpr (by simpa using hprefix)

end Erdos287.FactorableUpper
