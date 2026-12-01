import Erdos287.DoubleHeight.WatsonGeometryKernel
import Erdos287.DoubleHeight.GeometricFubini
import Erdos287.DoubleHeight.LogWindow
import Erdos287.KuznetsovRadial.CutoffPhysicalLimit

/-! The actual opposite-sign cutoff geometry is the physical Fourier approximate identity. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem integral_watsonCutoff_phase {D : ℝ} (hD : 0 < D) (s : ℝ) :
    (∫ d : ℝ, watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))) =
      (2 * Real.pi * D : ℝ) • watsonCutoffDensity (-D * s) := by
  let f : ℝ → ℂ := fun d => watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ))
  have hc := congrArg (fun z : ℂ => (D : ℝ) • z) (Measure.integral_comp_mul_left f D)
  rw [abs_of_pos (inv_pos.mpr hD), smul_smul, mul_inv_cancel₀ hD.ne', one_smul] at hc
  rw [watsonCutoffDensity, angularFourierDensity_eq_integral, smul_smul]
  have hs : (2 * Real.pi * D) * (1 / (2 * Real.pi)) = D := by field_simp
  rw [hs, ← hc]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  dsimp only [f]
  rw [mul_div_cancel_left₀ d hD.ne']
  congr 2
  push_cast
  ring

theorem integral_doubleGeometricKernel_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (s : ℝ) :
    (∫ r in Ioi (0 : ℝ), doubleGeometricKernel (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x (r, s)) =
      (2 * D / Real.pi : ℝ) •
        (watsonCutoffDensity (-D * s) * dilateDITest φ s x) := by
  calc
    _ = ∫ r in Ioi (0 : ℝ), (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        ((2 * Real.pi * (1 + geometricWatsonC x s / r ^ 2) : ℝ) •
          (φ (geometricWatsonP x s) *
            watsonCutoff ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r) / D) *
            Complex.exp (Complex.I * (s : ℂ) * ((2 * Real.pi * rationalDifference (geometricWatsonC x s) r : ℝ) : ℂ)))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact doubleGeometricKernel_cutoffWatson hφ hl hD hcut hx hr s
    _ = (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) • ∫ d : ℝ,
        φ (geometricWatsonP x s) * watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)) := by
      rw [integral_smul, integral_scaled_rationalDifference
        (fun d => φ (geometricWatsonP x s) * watsonCutoff (d / D) * Complex.exp (Complex.I * (s : ℂ) * (d : ℂ)))
        (geometricWatsonC_pos hx s) (by positivity : 0 < 2 * Real.pi)]
    _ = _ := by
      simp_rw [mul_assoc (φ (geometricWatsonP x s))]
      rw [integral_const_mul, integral_watsonCutoff_phase hD s]
      dsimp only [dilateDITest, inverseWatsonRoot, geometricWatsonP]
      simp only [Complex.real_smul]
      have hs : 1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * D) =
          (2 * D / Real.pi) * (1 / Real.sqrt (1 + s ^ 2)) := by field_simp
      calc
        _ = ((1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) * (2 * Real.pi * D) : ℝ) : ℂ) *
            (watsonCutoffDensity (-D * s) * φ (x / Real.sqrt (1 + s ^ 2))) := by push_cast; ac_rfl
        _ = _ := by rw [hs]; push_cast; ac_rfl

theorem doubleGeometricProfile_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 (-1) x =
      (2 / Real.pi : ℝ) • cutoffPhysicalAverage φ D x := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → -(logWindowRadius A C + 1) ≤ r ∧ r ≤ logWindowRadius A C + 1 :=
    fun _ hr => logWindow_support hr
  have hχone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ u = 1 := by
    intro u v huv
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  have hψone : ∀ u v, (cutoffWatsonSchwartz hφ hl hD hcut) !₂[u, v] ≠ 0 → χ v = 1 := by
    intro u v huv
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut huv
    exact logWindow_eq_one ha hb
  rw [doubleGeometricProfile_eq_swapped_positive _ hc hc hs hs hχone hψone _ _ hx]
  simp_rw [integral_doubleGeometricKernel_cutoffWatson hφ hl hD hcut hx]
  rw [integral_smul]
  have he : (∫ s : ℝ, watsonCutoffDensity (-D * s) * dilateDITest φ s x) =
      D⁻¹ • cutoffPhysicalAverage φ D x := by
    have hi := Measure.integral_comp_mul_left
      (fun s : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x) D
    rw [abs_of_pos (inv_pos.mpr hD)] at hi
    convert hi using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [mul_div_cancel_left₀ s hD.ne']
    congr 2
    ring
    rfl
  rw [he, smul_smul]
  congr 1
  field_simp

theorem doubleGeometricProfile_cutoffWatson_tendsto {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U x : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    Tendsto (fun D : {D : ℝ // 0 < D} =>
      doubleGeometricProfile (cutoffWatsonSchwartz hφ hl D.property hcut) 1 (-1) x)
      (Filter.comap Subtype.val atTop) (𝓝 ((2 / Real.pi : ℝ) • φ x)) := by
  have ht := ((cutoffPhysicalAverage_tendsto hφ.continuous hcut x).const_smul (2 / Real.pi : ℝ)).comp
    (show Tendsto (Subtype.val : {D : ℝ // 0 < D} → ℝ) (Filter.comap Subtype.val atTop) atTop from tendsto_comap)
  simpa only [Function.comp_def, doubleGeometricProfile_cutoffWatson hφ hl _ hcut hx] using ht

end
end Erdos287.DoubleHeight
