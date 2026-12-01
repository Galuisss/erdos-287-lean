module

public import Erdos287.SpectralResolution.Pairing

/-! Exact scalar spectral norm identities for the genuine complex Borel calculus. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realBoundedBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) (u : H) :
    ‖realBoundedBorelCalculus R hR f u‖ ^ 2 = ∫ t, f t ^ 2 ∂realScalarMeasure R hR u := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := fun t => f t ^ 2)
    measurable_subtype_coe (f.measurable.pow_const 2).stronglyMeasurable]
  exact boundedBorelCalculus_norm_sq R hR (f.restrictSpectrum R) u

theorem complexBoundedBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction ℝ) (u : H) :
    ‖complexBoundedBorelCalculus R hR f u‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂realScalarMeasure R hR u := by
  let F := realBoundedBorelCalculus R hR f.re
  let G := realBoundedBorelCalculus R hR f.im
  have hF : IsSelfAdjoint F := boundedBorelCalculus_isSelfAdjoint R hR _
  have hFG : (inner ℂ (F u) (G u)).im = 0 := by
    have hh : inner ℂ (F u) (G u) = inner ℂ u (F (G u)) := hF.isSymmetric u (G u)
    rw [hh]
    change (inner ℂ u ((F * G) u)).im = 0
    rw [show F * G = realBoundedBorelCalculus R hR (f.re.mul f.im) from
      (realBoundedBorelCalculus_mul R hR f.re f.im).symm]
    exact (boundedBorelCalculus_isSelfAdjoint R hR _).isSymmetric.im_inner_self_apply u
  have hnorm : ‖complexBoundedBorelCalculus R hR f u‖ ^ 2 = ‖F u‖ ^ 2 + ‖G u‖ ^ 2 := by
    change ‖F u + Complex.I • G u‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, hFG,
      sub_zero, mul_zero, add_zero]
  rw [hnorm, realBoundedBorelCalculus_norm_sq, realBoundedBorelCalculus_norm_sq,
    ← integral_add (f.re.memLp _).integrable_sq (f.im.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with t
  change (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem complexBoundedBorelCalculus_weighted_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction ℝ) (w : BoundedBorelFunction ℝ) (u : H) {C : ℝ}
    (hpoint : ∀ᵐ t ∂realScalarMeasure R hR u, w t ≤ C * ‖f t‖ ^ 2) :
    (∫ t, w t ∂realScalarMeasure R hR u) ≤ C * ‖complexBoundedBorelCalculus R hR f u‖ ^ 2 := by
  rw [complexBoundedBorelCalculus_norm_sq, ← integral_const_mul]
  have hfn : Integrable (fun t => ‖f t‖ ^ 2) (realScalarMeasure R hR u) := by
    have hre := (f.re.memLp (realScalarMeasure R hR u)).integrable_sq
    have him := (f.im.memLp (realScalarMeasure R hR u)).integrable_sq
    convert hre.add him using 1
    funext t
    change ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  exact integral_mono_ae ((w.memLp _).integrable (by norm_num)) (hfn.const_mul C) hpoint

end Erdos287.SpectralResolution
