import Erdos287.DoubleHeight.WatsonGeometry

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma geometricWatson_sum_eq_sqrt {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    2 * Real.pi * (r + geometricWatsonC x s / r) =
      Real.sqrt ((geometricWatsonP x s) ^ 2 +
        (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) := by
  have hc := geometricWatsonC_pos hx s
  have hleft : 0 < 2 * Real.pi * (r + geometricWatsonC x s / r) := by positivity
  have hsq : (2 * Real.pi * (r + geometricWatsonC x s / r)) ^ 2 =
      (geometricWatsonP x s) ^ 2 +
        (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2 := by
    unfold rationalDifference geometricWatsonC
    field_simp
    <;> ring
  have hroot := Real.sq_sqrt (show 0 ≤ (geometricWatsonP x s) ^ 2 +
    (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2 by positivity)
  have hroot0 := Real.sqrt_nonneg ((geometricWatsonP x s) ^ 2 +
    (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2)
  nlinarith only [hsq, hroot, hroot0, hleft]

theorem doubleGeometricKernel_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x r : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hr : 0 < r) (s : ℝ) :
    doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x (r, s) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 +
                (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) : ℂ)))) := by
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
    dsimp only [c, geometricWatsonC, P]
    field_simp
    <;> ring
  have hd : 2 * Real.pi * r - 2 * Real.pi * (c / r) = 2 * Real.pi * rationalDifference c r := by
    unfold rationalDifference
    ring
  rw [doubleGeometricKernel, if_pos hr, cutoffWatsonSchwartz_apply, hz,
    cutoffWatsonLogKernel_physical φ D ha hb hP hs, hd]
  have hphase : (2 * Real.pi * Complex.I) * (((s * (1 * r + 1 * (c / r)) : ℝ) : ℂ)) =
      Complex.I * (s : ℂ) *
        (Real.sqrt (P ^ 2 + (2 * Real.pi * rationalDifference c r) ^ 2) : ℂ) := by
    rw [← geometricWatson_sum_eq_sqrt hx hr s]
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

theorem integral_doubleGeometricKernel_cutoffWatson_sameSign {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (s : ℝ) :
    (∫ r in Ioi (0 : ℝ), doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x (r, s)) =
      (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (φ (geometricWatsonP x s) *
          ∫ d : ℝ, watsonCutoff (d / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ))) := by
  calc
    _ = ∫ r in Ioi (0 : ℝ), (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) *
              (Real.sqrt ((geometricWatsonP x s) ^ 2 +
                (2 * Real.pi * rationalDifference (geometricWatsonC x s) r) ^ 2) : ℂ)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact doubleGeometricKernel_cutoffWatson_sameSign hφ hl hD hcut hx hr s
    _ = (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) • ∫ d : ℝ,
        φ (geometricWatsonP x s) * watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) *
            (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)) := by
      rw [integral_smul, integral_scaled_rationalDifference
        (fun d ↦ φ (geometricWatsonP x s) * watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) *
            (Real.sqrt ((geometricWatsonP x s) ^ 2 + d ^ 2) : ℂ)))
        (geometricWatsonC_pos hx s) (by positivity : 0 < 2 * Real.pi)]
    _ = _ := by
      simp_rw [mul_assoc (φ (geometricWatsonP x s))]
      rw [integral_const_mul]

end
end Erdos287.DoubleHeight
