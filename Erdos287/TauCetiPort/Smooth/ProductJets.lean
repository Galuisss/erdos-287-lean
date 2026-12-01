module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open scoped ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial spatial jets of a smooth family are restrictions of its total jets. -/
theorem iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    (p : P) (x : E) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => f (p, y)) x =
      (iteratedFDeriv ℝ k f (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  let g := ContinuousLinearMap.inr ℝ P E
  have hshift : ContDiff ℝ ∞ (fun z : P × E => f ((p, 0) + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := g.iteratedFDeriv_comp_right hshift x (i := k) (by exact_mod_cast le_top)
  simpa [g, Function.comp_def, iteratedFDeriv_comp_add_left] using h

/-- Spatial derivatives of a jointly smooth family depend continuously on the parameter. -/
theorem continuous_iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (fun z : P × E => iteratedFDeriv ℝ k (fun y => f (z.1, y)) z.2) := by
  have he : (fun z : P × E => iteratedFDeriv ℝ k (fun y => f (z.1, y)) z.2) =
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin k => ContinuousLinearMap.inr ℝ P E)) ∘ iteratedFDeriv ℝ k f := by
    funext z
    exact iteratedFDeriv_slice hf z.1 z.2 k
  rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))

end Erdos287.TauCetiPort.Smooth
