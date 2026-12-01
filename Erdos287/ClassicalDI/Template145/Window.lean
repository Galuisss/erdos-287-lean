import Erdos287.ClassicalDI.Template145.Construction

/-! The strict finite sieve window `(38.997N, 38.999N]`. -/

namespace Erdos287.ClassicalDI.Template145

noncomputable section

def sieveWindowLower (N : ℝ) : ℕ := ⌊(38997 / 1000 : ℝ) * N⌋₊
def sieveWindowUpper (N : ℝ) : ℕ := ⌊(38999 / 1000 : ℝ) * N⌋₊

def finiteSieveWindow (N : ℝ) (W : ℕ) : Finset ℕ :=
  (Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N)).filter fun n => n ≡ 0 [MOD W]

theorem sieveWindow_mem_iff {N : ℝ} (hN : 0 ≤ N) (n : ℕ) :
    n ∈ Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N) ↔
      (38997 / 1000 : ℝ) * N < n ∧ (n : ℝ) ≤ (38999 / 1000 : ℝ) * N := by
  simp only [Finset.mem_Ioc, sieveWindowLower, sieveWindowUpper]
  rw [Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]

theorem sieveWindow_bounds {N : ℝ} (hN : 1000 ≤ N) :
    N ≤ (sieveWindowLower N : ℝ) ∧ (sieveWindowUpper N : ℝ) ≤ 40 * N ∧
      N / 1000 ≤ (sieveWindowUpper N : ℝ) - sieveWindowLower N := by
  have hNpos : 0 < N := by linarith
  have hfl := Nat.lt_floor_add_one ((38997 / 1000 : ℝ) * N)
  have hfu := Nat.floor_le (show 0 ≤ (38997 / 1000 : ℝ) * N by positivity)
  have hgl := Nat.lt_floor_add_one ((38999 / 1000 : ℝ) * N)
  have hgu := Nat.floor_le (show 0 ≤ (38999 / 1000 : ℝ) * N by positivity)
  unfold sieveWindowLower sieveWindowUpper
  constructor
  · linarith
  · constructor <;> linarith

theorem finiteSieveWindow_bounds {N : ℝ} (hN : 0 ≤ N) (W n : ℕ)
    (hn : n ∈ finiteSieveWindow N W) :
    (38997 / 1000 : ℝ) * N < n ∧ (n : ℝ) ≤ (38999 / 1000 : ℝ) * N :=
  (sieveWindow_mem_iff hN n).mp (Finset.mem_filter.mp hn).1

theorem sum_finiteSieveWindow (N : ℝ) (W : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ finiteSieveWindow N W, w n) =
      ∑ n ∈ Finset.Ioc (sieveWindowLower N) (sieveWindowUpper N),
        if n ≡ 0 [MOD W] then w n else 0 := by
  rw [finiteSieveWindow, Finset.sum_filter]

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

def sieveParameter (M : ℕ) : ℝ :=
  (groupTemplateDistanceScale L : ℝ) * M / G.template.modulus

def sieveInterval (M : ℕ) : Finset ℕ :=
  Finset.Ioc (sieveWindowLower (G.sieveParameter M)) (sieveWindowUpper (G.sieveParameter M))

theorem sieveInterval_scaled_bounds (hL : 0 < L) {n M : ℕ} (hM : 0 < M)
    (hn : n ∈ G.sieveInterval M) :
    (38997 / 1000 : ℝ) <
        (G.template.modulus * n : ℝ) / ((groupTemplateDistanceScale L : ℝ) * M) ∧
    (G.template.modulus * n : ℝ) / ((groupTemplateDistanceScale L : ℝ) * M) ≤
        (38999 / 1000 : ℝ) := by
  have hS : (0 : ℝ) < groupTemplateDistanceScale L := by
    exact_mod_cast groupTemplateDistanceScale_pos hL
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hD : (0 : ℝ) < G.template.modulus := by exact_mod_cast G.template.modulus_pos
  have hSM : (0 : ℝ) < (groupTemplateDistanceScale L : ℝ) * M := mul_pos hS hMr
  have hN : 0 ≤ G.sieveParameter M := by unfold sieveParameter; positivity
  obtain ⟨hlo, hhi⟩ := (sieveWindow_mem_iff hN n).mp hn
  dsimp only [sieveParameter] at hlo hhi
  constructor
  · apply (lt_div_iff₀ hSM).mpr
    have h := mul_lt_mul_of_pos_left hlo hD
    field_simp at h
    push_cast
    nlinarith
  · apply (div_le_iff₀ hSM).mpr
    have h := mul_le_mul_of_nonneg_left hhi hD.le
    field_simp at h
    push_cast
    nlinarith

end GroupedTemplateConstruction

end

end Erdos287.ClassicalDI.Template145
