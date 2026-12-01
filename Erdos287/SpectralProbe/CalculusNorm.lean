module

public import Erdos287.MaassPoincare.SurfaceSpectral
public import Erdos287.SpectralResolution.ComplexNorm

/-! Spectral norm identities for the actual surface Laplacian, including continuous measure. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare SpectralResolution

def surfaceComplexParameterFunction (f : ComplexBoundedBorelFunction ℝ) :
    ComplexBoundedBorelFunction ℝ where
  toFun t := f (operatorParameter t)
  measurable := f.measurable.comp operatorParameter_measurable
  bound := f.bound
  norm_le _ := f.norm_le _

def surfaceComplexBorelCalculus {N : ℕ} (hN : 0 < N) (f : ComplexBoundedBorelFunction ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  complexBoundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (surfaceComplexParameterFunction f)

lemma surfaceComplexBorelCalculus_eq {N : ℕ} (hN : 0 < N) (f : ComplexBoundedBorelFunction ℝ) :
    surfaceComplexBorelCalculus hN f = surfaceBorelCalculus hN f.re + Complex.I • surfaceBorelCalculus hN f.im := rfl

theorem surfaceBorelCalculus_norm_sq {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBorelCalculus hN f u‖ ^ 2 = ∫ r : ℝ, f r ^ 2 ∂surfaceSpectralMeasure hN u := by
  rw [surfaceBorelCalculus, realBoundedBorelCalculus_norm_sq,
    surfaceSpectralMeasure, operatorScalarMeasure,
    integral_map_of_stronglyMeasurable (f := fun r => f r ^ 2) operatorParameter_measurable
      (f.measurable.pow_const 2).stronglyMeasurable]
  rfl

theorem surfaceComplexBorelCalculus_norm_sq {N : ℕ} (hN : 0 < N)
    (f : ComplexBoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceComplexBorelCalculus hN f u‖ ^ 2 = ∫ r : ℝ, ‖f r‖ ^ 2 ∂surfaceSpectralMeasure hN u := by
  rw [surfaceComplexBorelCalculus, complexBoundedBorelCalculus_norm_sq,
    surfaceSpectralMeasure, operatorScalarMeasure,
    integral_map_of_stronglyMeasurable (f := fun r => ‖f r‖ ^ 2) operatorParameter_measurable
      (f.measurable.norm.pow_const 2).stronglyMeasurable]
  rfl

theorem surfaceComplexBorelCalculus_weighted_bound {N : ℕ} (hN : 0 < N)
    (f : ComplexBoundedBorelFunction ℝ) (w : BoundedBorelFunction ℝ)
    (u : Lp ℂ 2 (quotientArea N)) {C : ℝ}
    (hpoint : ∀ᵐ r ∂surfaceSpectralMeasure hN u, w r ≤ C * ‖f r‖ ^ 2) :
    (∫ r, w r ∂surfaceSpectralMeasure hN u) ≤ C * ‖surfaceComplexBorelCalculus hN f u‖ ^ 2 := by
  rw [surfaceComplexBorelCalculus_norm_sq, ← integral_const_mul]
  have hfn : Integrable (fun r => ‖f r‖ ^ 2) (surfaceSpectralMeasure hN u) := by
    have hre := (f.re.memLp (surfaceSpectralMeasure hN u)).integrable_sq
    have him := (f.im.memLp (surfaceSpectralMeasure hN u)).integrable_sq
    convert hre.add him using 1
    funext r
    change ‖f r‖ ^ 2 = (f r).re ^ 2 + (f r).im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  exact integral_mono_ae ((w.memLp _).integrable (by norm_num)) (hfn.const_mul C) hpoint

end

end Erdos287.SpectralProbe
