import Erdos287.TauCetiPort.Smooth.KernelSeries
import Erdos287.TauCetiPort.Smooth.CoefficientBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual Fourier coefficients' linear growth constant. -/
def exceptionalGrowth {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : ℝ :=
  ‖u‖ * singleVectorGrowth N / besselAverage r (1 / 100)

lemma exceptionalGrowth_nonneg {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : 0 ≤ exceptionalGrowth hN u r := by
  exact div_nonneg (mul_nonneg (norm_nonneg u) (singleVectorGrowth_pos N).le)
    (SpectralGap.besselAverage_pos_all r (by norm_num)).le

lemma exceptionalCoefficient_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : exceptionalCoefficient hN u r 0 = 0 := by
  simp [exceptionalCoefficient]

/-- The genuine smooth upper-half-plane reconstruction from the original quotient vector's
actual Fourier--K coefficients. -/
def exceptionalFourierReconstruction {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt z.im : ℂ) * fourierKIntegral (exceptionalCoefficient hN u r) r z

/-- Every original quotient vector produces an actual coordinate-smooth Fourier--K function. -/
theorem exceptionalFourierReconstruction_coordinateSmooth {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) : CoordinateSmooth (exceptionalFourierReconstruction hN u r) := by
  intro z
  have hK := fourierKIntegral_contDiffAt (exceptionalGrowth_nonneg hN u r)
    (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r (z := (z : ℂ)) z.im_pos
  have hsqrt : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.sqrt w.im : ℂ)) (z : ℂ) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ)
      ((Real.contDiffAt_sqrt z.im_pos.ne').comp (z : ℂ) Complex.imCLM.contDiff.contDiffAt)
  apply (hsqrt.mul hK).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
  simp only [exceptionalFourierReconstruction, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

/-- The smooth reconstruction is the absolutely convergent actual Fourier--K expansion. -/
theorem exceptionalFourierReconstruction_eq_tsum {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (z : UpperHalfPlane) :
    exceptionalFourierReconstruction hN u r z = ∑' n : ℤ,
      ((Real.sqrt z.im : ℂ) * exceptionalCoefficient hN u r n *
        (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ)) * phase n z.re := by
  rw [exceptionalFourierReconstruction, fourierKIntegral_eq_tsum (exceptionalGrowth_nonneg hN u r)
    (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r z.im_pos,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

/-- Absolute convergence holds on every genuine positive-height horocycle. -/
theorem exceptionalFourierReconstruction_summable {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖(Real.sqrt y : ℂ) * exceptionalCoefficient hN u r n *
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)‖) := by
  have h := Summable.mul_left ‖(Real.sqrt y : ℂ)‖
    (summable_fourierK_modes (exceptionalGrowth_nonneg hN u r)
      (exceptionalCoefficient_norm_le hN u r) (exceptionalCoefficient_zero hN u r) r hy)
  simpa only [norm_mul, mul_assoc] using h

end

end Erdos287.TauCetiPort.Smooth
