module

public import Erdos287.DoubleHeight.FourierTensor
public import Erdos287.DoubleHeight.WatsonCoordinates
public import Erdos287.KuznetsovRadial.WatsonCutoff
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! The actual compact smooth double-height kernel for cutoff Watson inversion. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff

def cutoffWatsonLogKernel (φ : ℝ → ℂ) (D : ℝ) (z : Plane) : ℂ :=
  (((Real.exp (z 0) + Real.exp (z 1)) / Real.pi ^ 2 : ℝ) : ℂ) *
    φ (watsonLogP (z 0, z 1)) * watsonCutoff (watsonLogD (z 0, z 1) / D)

theorem cutoffWatsonLogKernel_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (D : ℝ) :
    ContDiff ℝ ∞ (cutoffWatsonLogKernel φ D) := by
  have hp : ContDiff ℝ ∞ (fun z : Plane => watsonLogP (z 0, z 1)) := by
    unfold watsonLogP
    fun_prop
  have hd : ContDiff ℝ ∞ (fun z : Plane => watsonLogD (z 0, z 1) / D) := by
    unfold watsonLogD
    fun_prop
  have hsum : ContDiff ℝ ∞ (fun z : Plane => (Real.exp (z 0) + Real.exp (z 1)) / Real.pi ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => Real.exp (z 0) + Real.exp (z 1))).div_const _
  exact ((Complex.ofRealCLM.contDiff.comp hsum).mul (hφ.comp hp)).mul
    (watsonCutoff_contDiff.comp hd)

lemma watsonLogP_sq (u v : ℝ) :
    watsonLogP (u, v) ^ 2 = 4 * Real.exp u * Real.exp v := by
  have he : Real.exp ((u + v) / 2) ^ 2 = Real.exp u * Real.exp v := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [watsonLogP]
  nlinarith

lemma watson_positive_height_bounds {a b P l U D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hD : 0 ≤ D) (hPl : l ≤ P) (hPU : P ≤ U)
    (hP : P ^ 2 = 4 * a * b) (hd : |a - b| ≤ 2 * D) :
    l ^ 2 / (4 * (U + 2 * D + 1)) ≤ a ∧ a ≤ U + 2 * D + 1 ∧
      l ^ 2 / (4 * (U + 2 * D + 1)) ≤ b ∧ b ≤ U + 2 * D + 1 := by
  have hU : 0 < U := lt_of_lt_of_le (lt_of_lt_of_le hl hPl) hPU
  have hH : 0 < U + 2 * D + 1 := by positivity
  have hds : (a - b) ^ 2 ≤ (2 * D) ^ 2 := by
    have hs := (sq_le_sq₀ (abs_nonneg (a - b)) (by positivity : 0 ≤ 2 * D)).mpr hd
    simpa only [sq_abs] using hs
  have hpU : P ^ 2 ≤ U ^ 2 := (sq_le_sq₀ (by linarith : 0 ≤ P) hU.le).mpr hPU
  have hsum : a + b ≤ U + 2 * D := by nlinarith [mul_nonneg hU.le hD]
  have haH : a ≤ U + 2 * D + 1 := by linarith
  have hbH : b ≤ U + 2 * D + 1 := by linarith
  have hlP : l ^ 2 ≤ P ^ 2 := (sq_le_sq₀ hl.le (by linarith : 0 ≤ P)).mpr hPl
  refine ⟨(div_le_iff₀ (by positivity : 0 < 4 * (U + 2 * D + 1))).mpr ?_, haH,
    (div_le_iff₀ (by positivity : 0 < 4 * (U + 2 * D + 1))).mpr ?_, hbH⟩
  · nlinarith [mul_le_mul_of_nonneg_left hbH ha.le]
  · nlinarith [mul_le_mul_of_nonneg_left haH hb.le]

theorem cutoffWatsonLogKernel_support {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) {z : Plane}
    (hz : cutoffWatsonLogKernel φ D z ≠ 0) :
    Real.log (l ^ 2 / (4 * (U + 2 * D + 1))) ≤ z 0 ∧ z 0 ≤ Real.log (U + 2 * D + 1) ∧
      Real.log (l ^ 2 / (4 * (U + 2 * D + 1))) ≤ z 1 ∧ z 1 ≤ Real.log (U + 2 * D + 1) := by
  have hφ : φ (watsonLogP (z 0, z 1)) ≠ 0 := by
    intro hh
    exact hz (by simp only [cutoffWatsonLogKernel, hh, mul_zero, zero_mul])
  have hχ : watsonCutoff (watsonLogD (z 0, z 1) / D) ≠ 0 := by
    intro hh
    exact hz (by simp only [cutoffWatsonLogKernel, hh, mul_zero])
  obtain ⟨hPl, hPU⟩ := hcut _ hφ
  have hU : 0 < U := lt_of_lt_of_le (lt_of_lt_of_le hl hPl) hPU
  have hδ : 0 < l ^ 2 / (4 * (U + 2 * D + 1)) := by positivity
  obtain ⟨hχl, hχu⟩ := watsonCutoff_support hχ
  have hd : |Real.exp (z 0) - Real.exp (z 1)| ≤ 2 * D := by
    apply abs_le.mpr
    constructor
    · have hh := (le_div_iff₀ hD).mp hχl
      dsimp only [watsonLogD] at hh
      linarith
    · exact (div_le_iff₀ hD).mp hχu
  obtain ⟨ha, haH, hb, hbH⟩ := watson_positive_height_bounds
    (Real.exp_pos (z 0)) (Real.exp_pos (z 1)) hl hD.le hPl hPU (watsonLogP_sq _ _) hd
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log hδ ha,
    by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (z 0)) haH,
    by simpa only [Real.log_exp] using Real.log_le_log hδ hb,
    by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (z 1)) hbH⟩

theorem cutoffWatsonLogKernel_hasCompactSupport {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : HasCompactSupport (cutoffWatsonLogKernel φ D) := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  have hc : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane)) := by fun_prop
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc.prod isCompact_Icc).image hc)
  intro z hz
  obtain ⟨ha, hb, hc, hd⟩ := cutoffWatsonLogKernel_support hl hD hcut hz
  refine ⟨(z 0, z 1), ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

def cutoffWatsonSchwartz {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U D : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : SchwartzMap Plane ℂ :=
  (cutoffWatsonLogKernel_hasCompactSupport hl hD hcut).toSchwartzMap (cutoffWatsonLogKernel_contDiff hφ D)

@[simp] theorem cutoffWatsonSchwartz_apply {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U D : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (z : Plane) :
    cutoffWatsonSchwartz hφ hl hD hcut z = cutoffWatsonLogKernel φ D z := rfl

end
end Erdos287.DoubleHeight
