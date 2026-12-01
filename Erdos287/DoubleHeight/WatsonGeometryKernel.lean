import Erdos287.DoubleHeight.GeometricTensor
import Erdos287.DoubleHeight.WatsonSpectral
import Erdos287.DoubleHeight.WatsonGeometricCoordinates

/-! Pointwise identification of the actual double-height geometric kernel. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma watsonLogP_log {a b P : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : 0 < P)
    (hs : P ^ 2 = 4 * a * b) : watsonLogP (Real.log a, Real.log b) = P := by
  have hh := watsonLogP_sq (Real.log a) (Real.log b)
  rw [Real.exp_log ha, Real.exp_log hb] at hh
  have hp : 0 < watsonLogP (Real.log a, Real.log b) := by unfold watsonLogP; positivity
  nlinarith

lemma cutoffWatsonLogKernel_physical (φ : ℝ → ℂ) (D : ℝ) {a b P : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hs : P ^ 2 = 4 * a * b) :
    cutoffWatsonLogKernel φ D !₂[Real.log a, Real.log b] =
      (((a + b) / Real.pi ^ 2 : ℝ) : ℂ) * φ P * watsonCutoff ((a - b) / D) := by
  simp only [cutoffWatsonLogKernel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    watsonLogP_log ha hb hP hs, watsonLogD, Real.exp_log ha, Real.exp_log hb]

def geometricWatsonP (x s : ℝ) : ℝ := x / Real.sqrt (1 + s ^ 2)
def geometricWatsonC (x s : ℝ) : ℝ := (geometricWatsonP x s / (4 * Real.pi)) ^ 2

lemma geometricWatsonP_pos {x : ℝ} (hx : 0 < x) (s : ℝ) : 0 < geometricWatsonP x s :=
  div_pos hx (Real.sqrt_pos.mpr (by positivity))

lemma geometricWatsonC_pos {x : ℝ} (hx : 0 < x) (s : ℝ) : 0 < geometricWatsonC x s :=
  sq_pos_of_pos (div_pos (geometricWatsonP_pos hx s) (by positivity))

lemma geometricWatsonC_eq (x s : ℝ) :
    geometricWatsonC x s = (x / (4 * Real.pi)) ^ 2 / (1 + s ^ 2) := by
  have hs : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  unfold geometricWatsonC geometricWatsonP
  field_simp
  nlinarith

theorem doubleGeometricKernel_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x r : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x (r, s) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r : ℝ) : ℂ)))) := by
  let P := geometricWatsonP x s
  let c := geometricWatsonC x s
  have hP : 0 < P := geometricWatsonP_pos hx s
  have hc : 0 < c := geometricWatsonC_pos hx s
  have ha : 0 < 2 * Real.pi * r := by positivity
  have hb : 0 < 2 * Real.pi * (c / r) := by positivity
  have hz : (x / (4 * Real.pi)) ^ 2 / (r * (1 + s ^ 2)) = c / r := by
    dsimp only [c]
    rw [geometricWatsonC_eq]
    field_simp
  have hs : P ^ 2 = 4 * (2 * Real.pi * r) * (2 * Real.pi * (c / r)) := by
    dsimp only [c, geometricWatsonC]
    dsimp only [P]
    field_simp
    <;> ring
  have hd : 2 * Real.pi * r - 2 * Real.pi * (c / r) = 2 * Real.pi * rationalDifference c r := by
    unfold rationalDifference
    ring
  rw [doubleGeometricKernel, if_pos hr, cutoffWatsonSchwartz_apply, hz,
    cutoffWatsonLogKernel_physical φ D ha hb hP hs, hd]
  have hphase : (2 * Real.pi * Complex.I) * (((s * (1 * r + -1 * (c / r)) : ℝ) : ℂ)) =
      Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference c r : ℝ) : ℂ) := by
    unfold rationalDifference
    push_cast
    ring
  rw [hphase]
  have hscalar : 1 / (r * Real.sqrt (1 + s ^ 2)) *
      ((2 * Real.pi * r + 2 * Real.pi * (c / r)) / Real.pi ^ 2) =
      1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * (1 + c / r ^ 2)) := by
    field_simp
    <;> ring
  simp only [Complex.real_smul, smul_eq_mul]
  simp only [← mul_assoc]
  rw [← Complex.ofReal_mul, hscalar, Complex.ofReal_mul]

end
end Erdos287.DoubleHeight
