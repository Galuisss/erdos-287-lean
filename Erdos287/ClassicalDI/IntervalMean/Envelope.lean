import Erdos287.ClassicalDI.IntervalMean.Columns
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite maxima over actual integer subintervals. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

theorem isInterval_empty : IsInterval (∅ : Finset ℤ) := ⟨1, 0, by decide⟩

def subintervals (I : Finset ℤ) : Finset (Finset ℤ) :=
  I.powerset.filter IsInterval

theorem mem_subintervals {I J : Finset ℤ} : J ∈ subintervals I ↔ J ⊆ I ∧ IsInterval J := by
  classical
  simp only [subintervals, mem_filter, mem_powerset]

theorem subintervals_nonempty (I : Finset ℤ) : (subintervals I).Nonempty := by
  exact ⟨∅, mem_subintervals.mpr ⟨empty_subset _, isInterval_empty⟩⟩

def envelope (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) : ℝ :=
  (subintervals I).sup' (subintervals_nonempty I)
    (fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)

theorem le_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2 ≤ envelope L Y hY I := by
  exact le_sup' (f := fun J => ‖windowSum L Y hY J (fun _ => 1)‖ ^ 2)
    (mem_subintervals.mpr ⟨hJI, hJ⟩)

theorem envelope_nonneg (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) :
    0 ≤ envelope L Y hY I := by
  exact (sq_nonneg _).trans (le_envelope L Y hY (empty_subset I) isInterval_empty)

theorem norm_windowSum_le_sqrt_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J (fun _ => 1)‖ ≤ Real.sqrt (envelope L Y hY I) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (envelope_nonneg L Y hY I)]
  exact le_envelope L Y hY hJI hJ

def frequencyWindow (P : ℝ) : Finset ℤ := Icc ⌈P⌉ ⌊2 * P⌋

theorem inWindow_subset {I : Finset ℤ} {P : ℝ} (hI : InWindow I P) :
    I ⊆ frequencyWindow P := by
  intro n hn
  exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hI n hn).1, Int.le_floor.mpr (hI n hn).2⟩

theorem frequencyWindow_inWindow (P : ℝ) : InWindow (frequencyWindow P) P := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  exact ⟨(Int.le_ceil P).trans (by exact_mod_cast hl),
    (by exact_mod_cast hu : (n : ℝ) ≤ (⌊2 * P⌋ : ℤ)).trans (Int.floor_le _)⟩

def intervalSup (L Y P : ℝ) (hY : 0 < Y) : ℝ := envelope L Y hY (frequencyWindow P)

theorem intervalSup_nonneg (L Y P : ℝ) (hY : 0 < Y) : 0 ≤ intervalSup L Y P hY :=
  envelope_nonneg L Y hY _

theorem intervalMean_le_sup (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hI : IsInterval I) (hIP : InWindow I P) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I (fun _ => 1) hn0 ≤ intervalSup L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  exact le_envelope L Y hY (inWindow_subset hIP) hI

theorem intervalSup_le (L Y : ℝ) (hY : 0 < Y) {P B : ℝ} (hP : 0 < P)
    (h : ∀ I : Finset ℤ, IsInterval I → (hIP : InWindow I P) →
      mean L Y I (fun _ => 1) (nonzero_of_inWindow hP hIP) ≤ B) :
    intervalSup L Y P hY ≤ B := by
  apply sup'_le (subintervals_nonempty (frequencyWindow P))
    (fun I => ‖windowSum L Y hY I (fun _ => 1)‖ ^ 2)
  intro I hI
  have hmem := mem_subintervals.mp hI
  have hIP : InWindow I P := fun n hn => frequencyWindow_inWindow P n (hmem.1 hn)
  rw [windowSum_norm_sq L Y hY I _ (nonzero_of_inWindow hP hIP)]
  exact h I hmem.2 hIP

end
end Erdos287.ClassicalDI.IntervalMean
