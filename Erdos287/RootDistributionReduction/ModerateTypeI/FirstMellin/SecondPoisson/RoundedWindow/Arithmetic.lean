module

public import Erdos287.DIBilinear.DyadicCauchy
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def secondHWindowEnd (j : ℕ) : ℕ := 3 * 2 ^ j - 1

def secondHWindowScale (j : ℕ) : ℝ := (secondHWindowEnd j : ℝ) / 2

def secondHWindow (j : ℕ) : Finset ℕ := DIBilinear.naturalDyadicWindow (secondHWindowScale j)

theorem secondHWindowEnd_ge_two (j : ℕ) : 2 ≤ secondHWindowEnd j := by
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  unfold secondHWindowEnd
  omega

theorem secondHWindowEnd_succ (j : ℕ) :
    secondHWindowEnd (j + 1) = 2 * secondHWindowEnd j + 1 := by
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  simp only [secondHWindowEnd, pow_succ]
  omega

theorem secondHWindowScale_one_le (j : ℕ) : 1 ≤ secondHWindowScale j := by
  have h : (2 : ℝ) ≤ secondHWindowEnd j := by exact_mod_cast secondHWindowEnd_ge_two j
  unfold secondHWindowScale
  linarith

theorem secondHWindowEnd_mono : Monotone secondHWindowEnd := by
  apply monotone_nat_of_le_succ
  intro j
  rw [secondHWindowEnd_succ]
  omega

theorem secondHWindowScale_mono : Monotone secondHWindowScale := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast secondHWindowEnd_mono hij) (by norm_num)

theorem secondHWindow_mem (j n : ℕ) :
    n ∈ secondHWindow j ↔ 1 ≤ n ∧ n ≤ secondHWindowEnd j ∧ secondHWindowEnd j ≤ 2 * n := by
  unfold secondHWindow DIBilinear.naturalDyadicWindow secondHWindowScale
  rw [show 2 * ((secondHWindowEnd j : ℝ) / 2) = (secondHWindowEnd j : ℝ) by ring,
    Nat.floor_natCast]
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hn, htop⟩, hlow⟩
    refine ⟨hn, htop, ?_⟩
    have hh : (secondHWindowEnd j : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast hh
  · rintro ⟨hn, htop, hlow⟩
    refine ⟨⟨hn, htop⟩, ?_⟩
    have hh : (secondHWindowEnd j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hlow
    linarith

theorem secondHWindow_zero : secondHWindow 0 = Icc 1 2 := by
  ext n
  rw [secondHWindow_mem]
  norm_num [secondHWindowEnd]
  omega

theorem secondHWindow_succ (j : ℕ) :
    secondHWindow (j + 1) = Icc (secondHWindowEnd j + 1) (secondHWindowEnd (j + 1)) := by
  ext n
  rw [secondHWindow_mem]
  simp only [mem_Icc, secondHWindowEnd_succ]
  have h := secondHWindowEnd_ge_two j
  omega

theorem secondHWindow_sum {A : Type*} [AddCommMonoid A] (J : ℕ) (f : ℕ → A) :
    (∑ n ∈ Icc 1 (secondHWindowEnd J), f n) =
      ∑ j ∈ range (J + 1), ∑ n ∈ secondHWindow j, f n := by
  classical
  induction J with
  | zero => simp [secondHWindow_zero, secondHWindowEnd]
  | succ J ih =>
    have he : Icc 1 (secondHWindowEnd (J + 1)) =
        Icc 1 (secondHWindowEnd J) ∪
          Icc (secondHWindowEnd J + 1) (secondHWindowEnd (J + 1)) := by
      ext n
      simp only [mem_union, mem_Icc, secondHWindowEnd_succ]
      have h := secondHWindowEnd_ge_two J
      omega
    have hd : Disjoint (Icc 1 (secondHWindowEnd J))
        (Icc (secondHWindowEnd J + 1) (secondHWindowEnd (J + 1))) := by
      apply disjoint_left.mpr
      intro n hn hm
      have h₁ := (mem_Icc.mp hn).2
      have h₂ := (mem_Icc.mp hm).1
      omega
    rw [he, sum_union hd, ih]
    conv_rhs => rw [sum_range_succ]
    rw [secondHWindow_succ]

def secondHRoundIndex (Y : ℝ) : ℕ := Nat.log 2 ⌊Y⌋₊

def secondHRoundHeight (Y : ℝ) : ℕ := secondHWindowEnd (secondHRoundIndex Y)

theorem secondHRoundHeight_bounds {Y : ℝ} (hY : 1 ≤ Y) :
    Y ≤ (secondHRoundHeight Y : ℝ) ∧ (secondHRoundHeight Y : ℝ) ≤ 3 * Y := by
  let n := ⌊Y⌋₊
  have hn : 0 < n := by
    have hh : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hb := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1 < (2 : ℕ)), hn.ne'⟩)).mp
    (rfl : Nat.log 2 n = Nat.log 2 n)
  have hp : 0 < (2 : ℕ) ^ Nat.log 2 n := pow_pos (by decide) _
  have hlo : n + 1 ≤ secondHWindowEnd (Nat.log 2 n) := by
    rw [pow_succ] at hb
    unfold secondHWindowEnd
    omega
  have hhi : secondHWindowEnd (Nat.log 2 n) ≤ 3 * n := by
    unfold secondHWindowEnd
    omega
  have hf : (n : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hf' : Y < (n : ℝ) + 1 := Nat.lt_floor_add_one Y
  constructor
  · apply hf'.le.trans
    change (n : ℝ) + 1 ≤ (secondHWindowEnd (Nat.log 2 n) : ℝ)
    exact_mod_cast hlo
  · change (secondHWindowEnd (Nat.log 2 n) : ℝ) ≤ 3 * Y
    have hh : (secondHWindowEnd (Nat.log 2 n) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hhi
    linarith

end
end Erdos287.PairPrimeMoment
