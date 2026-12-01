import Erdos287.SpectralProbe.BandMassCompatibility
import Erdos287.SpectralProbe.ExceptionalNorm
import Mathlib.Data.Int.Interval

/-! The classical exceptional interval energy in the original surface PVM. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

def exceptionalBand : Set ℝ := Ico (3 / 16) (1 / 4)

theorem measurableSet_exceptionalBand : MeasurableSet exceptionalBand := measurableSet_Ico

theorem exceptionalBand_subset : exceptionalBand ⊆ Icc (0 : ℝ) (1 / 4) := by
  intro x hx
  exact ⟨by have := hx.1; linarith, hx.2.le⟩

theorem exceptionalBand_parameter {x : ℝ} (hx : x ∈ exceptionalBand) :
    0 ≤ Real.sqrt (1 / 4 - x) ∧ Real.sqrt (1 / 4 - x) ≤ 1 / 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h : 1 / 4 - x ≤ (1 / 4 : ℝ) ^ 2 := by have := hx.1; linarith
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))

def surfaceMass {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∫ x in exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - x))
    ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)

def levelWindow (L : ℝ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun N => L ≤ (N : ℝ) ∧ (N : ℝ) < 2 * L))

theorem levelWindow_pos {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : 0 < N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1

theorem levelWindow_lower {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : L ≤ (N : ℝ) :=
  (Finset.mem_filter.mp hN).2.1

theorem levelWindow_upper {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : (N : ℝ) < 2 * L :=
  (Finset.mem_filter.mp hN).2.2

def mean (L Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ N : levelWindow L, surfaceMass (levelWindow_pos N.property) Y I a hn0

def IsInterval (I : Finset ℤ) : Prop :=
  ∃ a b : ℤ, I = Finset.Icc a b

def InWindow (I : Finset ℤ) (P : ℝ) : Prop :=
  ∀ n ∈ I, P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P

theorem nonzero_of_inWindow {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : InWindow I P) : ∀ n ∈ I, n ≠ 0 := by
  intro n hn hz
  have h := (hI n hn).1
  rw [hz, Int.cast_zero] at h
  linarith

theorem surfaceMass_nonneg {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    0 ≤ surfaceMass hN Y I a hn0 :=
  integral_nonneg (fun _ => Real.rpow_nonneg hY _)

theorem mean_nonneg (L : ℝ) {Y : ℝ} (hY : 0 ≤ Y) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : 0 ≤ mean L Y I a hn0 :=
  Finset.sum_nonneg (fun N _ => surfaceMass_nonneg _ hY I a hn0)

end
end Erdos287.ClassicalDI.IntervalMean
