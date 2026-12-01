import Erdos287.BesselConnection.Schlafli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A native product formula for the modified Bessel kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

private def sumDiff (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0 + v 1, v 0 - v 1]

private lemma sumDiff_measurable : Measurable sumDiff := by
  unfold sumDiff
  fun_prop

private lemma sumDiff_map : Measure.map sumDiff volume = (1 / 2 : ℝ≥0∞) • volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hA : A.det = -2 := by norm_num [A, Matrix.det_fin_two]
  have hL : Matrix.toLin' A = sumDiff := by
    ext v i
    fin_cases i <;> simp [A, sumDiff, Matrix.toLin'_apply, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail, sub_eq_add_neg]
  rw [← hL, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; norm_num), hA]
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma integral_sumDiff {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) :
    (∫ v, f (sumDiff v)) = (1 / 2 : ℝ) • ∫ v, f v := by
  rw [← integral_map sumDiff_measurable.aemeasurable hf.aestronglyMeasurable,
    sumDiff_map, integral_smul_measure]
  norm_num

private lemma integrable_sumDiff {f : (Fin 2 → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun v => f (sumDiff v)) := by
  have h : Integrable f (Measure.map sumDiff volume) := by
    rw [sumDiff_map]
    exact hf.smul_measure (by norm_num)
  exact h.comp_measurable sumDiff_measurable

private lemma wholeIntegrand_sumDiff (ν : ℂ) (x r s : ℝ) :
    BesselConnection.wholeIntegrand ν x (r + s) *
        BesselConnection.wholeIntegrand ν x (r - s) =
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r := by
  unfold BesselConnection.wholeIntegrand
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul]
  rw [show Real.exp (-x * Real.cosh (r + s)) * Real.exp (-x * Real.cosh (r - s)) =
      Real.exp (-(2 * x * Real.cosh s) * Real.cosh r) by
    rw [← Real.exp_add, Real.cosh_add, Real.cosh_sub]
    congr 1
    ring]
  push_cast
  rw [show Complex.exp (ν * ((r : ℂ) + s)) * Complex.exp (ν * ((r : ℂ) - s)) =
      Complex.exp (2 * ν * (r : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]

private lemma integrable_doubledKernel (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ =>
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh p.2) p.1) := by
  let f : (Fin 2 → ℝ) → ℂ := fun v =>
    BesselConnection.wholeIntegrand ν x (v 0) *
      BesselConnection.wholeIntegrand ν x (v 1)
  have hf : Integrable f := by
    exact (volume_preserving_finTwoArrow ℝ).integrable_comp_of_integrable
      ((BesselConnection.integrable_wholeIntegrand ν hx).mul_prod
        (BesselConnection.integrable_wholeIntegrand ν hx))
  have hcomp : Integrable ((fun p : ℝ × ℝ =>
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh p.2) p.1) ∘
        MeasurableEquiv.finTwoArrow) := by
    convert! integrable_sumDiff hf using 1
    ext v
    exact (wholeIntegrand_sumDiff ν x (v 0) (v 1)).symm
  exact ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mp hcomp

/-- The native K product kernel is absolutely integrable on the full radial line. -/
theorem integrable_K_double_cosh (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun s : ℝ => BesselTransform.K (2 * ν) (2 * x * Real.cosh s)) := by
  have h := (integrable_doubledKernel ν hx).integral_prod_right
  have heq (s : ℝ) : (∫ r : ℝ,
      BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r) =
        2 * BesselTransform.K (2 * ν) (2 * x * Real.cosh s) :=
    BesselConnection.integral_wholeIntegrand _ (by positivity)
  simp_rw [heq] at h
  simpa using h.const_mul (1 / 2 : ℂ)

/-- Product formula obtained directly from the absolutely convergent native K integrals. -/
theorem K_mul_self_eq_integral_double_cosh (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    BesselTransform.K ν x * BesselTransform.K ν x =
      ∫ s : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh s) := by
  let f : (Fin 2 → ℝ) → ℂ := fun v =>
    BesselConnection.wholeIntegrand ν x (v 0) *
      BesselConnection.wholeIntegrand ν x (v 1)
  have hf : Continuous f := by unfold f BesselConnection.wholeIntegrand; fun_prop
  have hsum := integral_sumDiff hf
  have hleft : (∫ v, f (sumDiff v)) =
      2 * ∫ s : ℝ, BesselTransform.K (2 * ν) (2 * x * Real.cosh s) := by
    have heq : (fun v => f (sumDiff v)) =
        (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand (2 * ν)
          (2 * x * Real.cosh p.2) p.1) ∘ MeasurableEquiv.finTwoArrow := by
      ext v
      exact wholeIntegrand_sumDiff ν x (v 0) (v 1)
    rw [heq]
    simp only [Function.comp_def]
    rw [(volume_preserving_finTwoArrow ℝ).integral_comp'
      (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand (2 * ν)
        (2 * x * Real.cosh p.2) p.1)]
    rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_doubledKernel ν hx)]
    dsimp only
    have heq (s : ℝ) : (∫ r : ℝ,
        BesselConnection.wholeIntegrand (2 * ν) (2 * x * Real.cosh s) r) =
          2 * BesselTransform.K (2 * ν) (2 * x * Real.cosh s) :=
      BesselConnection.integral_wholeIntegrand _ (by positivity)
    simp_rw [heq]
    exact integral_const_mul _ _
  have hright : (∫ v, f v) = 4 * (BesselTransform.K ν x * BesselTransform.K ν x) := by
    change (∫ v, ((fun p : ℝ × ℝ => BesselConnection.wholeIntegrand ν x p.1 *
      BesselConnection.wholeIntegrand ν x p.2) ∘ MeasurableEquiv.finTwoArrow) v) = _
    simp only [Function.comp_def]
    rw [(volume_preserving_finTwoArrow ℝ).integral_comp'
      (fun p : ℝ × ℝ => BesselConnection.wholeIntegrand ν x p.1 *
        BesselConnection.wholeIntegrand ν x p.2),
      Measure.volume_eq_prod, integral_prod_mul,
      BesselConnection.integral_wholeIntegrand ν hx]
    ring
  rw [hleft, hright] at hsum
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hsum
  norm_num [smul_eq_mul] at hsum
  linear_combination -hsum / 2

end

end Erdos287.KuznetsovRadial
