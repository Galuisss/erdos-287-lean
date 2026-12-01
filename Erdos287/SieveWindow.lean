import Erdos287.ThresholdBounds

/-! The exact integer endpoints and length of the 26-group sieve window. -/

namespace Erdos287

noncomputable section

def sieveWindowLower (N : ℝ) : ℕ := ⌈(6997 / 1000 : ℝ) * N⌉₊ - 1
def sieveWindowUpper (N : ℝ) : ℕ := ⌊(6999 / 1000 : ℝ) * N⌋₊

def finiteSieveWindow (N : ℝ) (W : ℕ) : Finset ℕ :=
  (Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N)).filter fun n => n ≡ 0 [MOD W]

theorem sieveWindow_Ioc_eq (N : ℝ) (hN : 0 < N) :
    Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N) =
      Finset.Icc ⌈(6997 / 1000 : ℝ) * N⌉₊ ⌊(6999 / 1000 : ℝ) * N⌋₊ := by
  have hceil : 0 < ⌈(6997 / 1000 : ℝ) * N⌉₊ := Nat.ceil_pos.mpr (by positivity)
  ext n
  simp only [sieveWindowLower, sieveWindowUpper, Finset.mem_Ioc, Finset.mem_Icc]
  omega

theorem sieveWindow_bounds {N : ℝ} (hN : 1000 ≤ N) :
    N ≤ (sieveWindowLower N : ℝ) ∧ (sieveWindowUpper N : ℝ) ≤ 10 * N ∧
      N / 1000 ≤ (sieveWindowUpper N : ℝ) - sieveWindowLower N := by
  have hNpos : 0 < N := by linarith
  have hcpos : 0 < ⌈(6997 / 1000 : ℝ) * N⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlcast : (sieveWindowLower N : ℝ) = (⌈(6997 / 1000 : ℝ) * N⌉₊ : ℝ) - 1 := by
    rw [sieveWindowLower, Nat.cast_sub (by omega : 1 ≤ ⌈(6997 / 1000 : ℝ) * N⌉₊), Nat.cast_one]
  have hcl := Nat.le_ceil ((6997 / 1000 : ℝ) * N)
  have hcu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (6997 / 1000 : ℝ) * N)
  have hfl := Nat.lt_floor_add_one ((6999 / 1000 : ℝ) * N)
  have hfu := Nat.floor_le (by positivity : 0 ≤ (6999 / 1000 : ℝ) * N)
  change N ≤ (sieveWindowLower N : ℝ) ∧
    (⌊(6999 / 1000 : ℝ) * N⌋₊ : ℝ) ≤ 10 * N ∧ _
  rw [hlcast]
  dsimp only [sieveWindowUpper]
  constructor
  · linarith
  · constructor <;> linarith

theorem sieveWindowLower_lt_upper {N : ℝ} (hN : 1000 ≤ N) :
    sieveWindowLower N < sieveWindowUpper N := by
  have h := (sieveWindow_bounds hN).2.2
  have hreal : (sieveWindowLower N : ℝ) < sieveWindowUpper N := by linarith
  exact_mod_cast hreal

attribute [local irreducible] sieveDimension M26

theorem thousand_le_of_M26_quarter_le {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    1000 ≤ N := by
  have hlog := two_pow_le_log_of_M26_quarter_le (e := 10)
    (by have := threshold_exponent_ge_1024; omega) hN
  have hsmall : (1024 : ℝ) ≤ Real.log N := by norm_num only [show (2 : ℝ) ^ 10 = 1024 by norm_num] at hlog; exact hlog
  have hle := Real.log_le_self (pos_of_M26_quarter_le hN).le
  linarith

theorem sieveWindow_bounds_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ≤ (sieveWindowLower N : ℝ) ∧ (sieveWindowUpper N : ℝ) ≤ 10 * N ∧
      N / 1000 ≤ (sieveWindowUpper N : ℝ) - sieveWindowLower N :=
  sieveWindow_bounds (thousand_le_of_M26_quarter_le hN)

theorem finiteSieveWindow_subset {N : ℝ} (hN : 0 < N) (W : ℕ) :
    finiteSieveWindow N W ⊆
      Finset.Icc ⌈(6997 / 1000 : ℝ) * N⌉₊ ⌊(6999 / 1000 : ℝ) * N⌋₊ := by
  rw [← sieveWindow_Ioc_eq N hN]
  exact Finset.filter_subset _ _

theorem sum_finiteSieveWindow (N : ℝ) (W : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ finiteSieveWindow N W, w n) =
      ∑ n ∈ Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N),
        if n ≡ 0 [MOD W] then w n else 0 := by
  rw [finiteSieveWindow, Finset.sum_filter]

end

end Erdos287
