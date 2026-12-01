module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open Set
open scoped ContDiff

/-- A twice differentiable scalar ODE with smooth potential bootstraps to every order on an
open real domain. This is the one-dimensional local regularity step used for the genuine
surface eigenvector Fourier coefficients. -/
theorem contDiffOn_of_secondDeriv_eq_mul {s : Set ℝ} (hs : IsOpen s) {f V : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hV : ContDiffOn ℝ ∞ V s)
    (hode : ∀ x ∈ s, iteratedDeriv 2 f x = V x * f x) :
    ContDiffOn ℝ ∞ f s := by
  have hdf : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  have hd0 := hf.differentiableOn (by norm_num)
  have hd1 := hdf.differentiableOn (by norm_num)
  have hnat : ∀ n : ℕ, ContDiffOn ℝ n f s := by
    intro n
    induction n with
    | zero => exact hf.of_le (by norm_num)
    | succ n ih =>
      have hdd : ContDiffOn ℝ n (deriv (deriv f)) s := by
        apply ((hV.of_le (by simp)).mul ih).congr
        intro x hx
        simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
          iteratedDeriv_one, iteratedDeriv_zero] using hode x hx
      have hd : ContDiffOn ℝ (n + 1) (deriv f) s := by
        apply (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr
        exact ⟨hd1, by simp, hdd⟩
      have hh : ContDiffOn ℝ ((n + 1 : ℕ) + 1) f s := by
        apply (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr
        exact ⟨hd0, by simp, hd⟩
      exact hh.of_le (by exact_mod_cast Nat.le_succ (n + 1))
  exact contDiffOn_infty.mpr hnat

end Erdos287.TauCetiPort.Smooth
