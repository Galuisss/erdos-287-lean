module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Tactic

/-! Exact logarithmic Watson coordinates, with their full Lebesgue Jacobian. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

def logSumDifference (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.1 - p.2)

theorem logSumDifference_map :
    Measure.map logSumDifference volume = (1 / 2 : ℝ≥0∞) • volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hA : A.det = -2 := by norm_num [A, Matrix.det_fin_two]
  have he : (logSumDifference ∘ MeasurableEquiv.finTwoArrow) =
      MeasurableEquiv.finTwoArrow ∘ Matrix.toLin' A := by
    ext p <;> simp [logSumDifference, A, Matrix.toLin'_apply, Matrix.mulVec,
      sub_eq_add_neg, MeasurableEquiv.finTwoArrow, Matrix.vecHead, Matrix.vecTail]
  have h := congrArg (Measure.map MeasurableEquiv.finTwoArrow)
    (Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; norm_num))
  rw [Measure.map_smul _ MeasurableEquiv.finTwoArrow.measurable.aemeasurable] at h
  rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable (by fun_prop), ← he,
    ← Measure.map_map (by unfold logSumDifference; fun_prop)
      MeasurableEquiv.finTwoArrow.measurable,
    (volume_preserving_finTwoArrow ℝ).map_eq, hA] at h
  norm_num at h ⊢
  have hs : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hs] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_logSumDifference {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ p, f (logSumDifference p)) = (1 / 2 : ℝ) • ∫ p, f p := by
  rw [← integral_map (by unfold logSumDifference; fun_prop) hf.aestronglyMeasurable,
    logSumDifference_map, integral_smul_measure]
  norm_num

theorem integrable_logSumDifference {f : ℝ × ℝ → E} (hf : Integrable f) :
    Integrable (fun p => f (logSumDifference p)) := by
  have hi : Integrable f (Measure.map logSumDifference volume) := by
    rw [logSumDifference_map]
    exact hf.smul_measure (by norm_num)
  exact hi.comp_measurable (by unfold logSumDifference; fun_prop)

theorem integral_scaled_sinh (f : ℝ → E) {P : ℝ} (hP : 0 < P) :
    (∫ t : ℝ, (P * Real.cosh t) • f (P * Real.sinh t)) = ∫ d : ℝ, f d := by
  have him : (fun t : ℝ => P * Real.sinh t) '' univ = univ := by
    apply Set.eq_univ_of_forall
    intro d
    obtain ⟨t, ht⟩ := Real.sinh_surjective (d / P)
    exact ⟨t, mem_univ _, by dsimp only; rw [ht]; field_simp⟩
  have hinj : Function.Injective (fun t : ℝ => P * Real.sinh t) :=
    (mul_right_injective₀ hP.ne').comp Real.sinh_injective
  have hd (t : ℝ) := (Real.hasDerivAt_sinh t).const_mul P
  have hi := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (mul_pos hP (Real.cosh_pos _))] using hi.symm

theorem integral_scaled_exp (f : ℝ → E) :
    (∫ q : ℝ, (2 * Real.exp q) • f (2 * Real.exp q)) = ∫ P in Ioi (0 : ℝ), f P := by
  have him : (fun q : ℝ => 2 * Real.exp q) '' univ = Ioi (0 : ℝ) := by
    ext P
    constructor
    · rintro ⟨q, _, rfl⟩
      exact mul_pos (by norm_num) (Real.exp_pos _)
    · intro hP
      refine ⟨Real.log (P / 2), mem_univ _, ?_⟩
      dsimp only
      rw [Real.exp_log (by exact div_pos hP (by norm_num))]
      ring
  have hinj : Function.Injective (fun q : ℝ => 2 * Real.exp q) :=
    (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0)).comp Real.exp_injective
  have hi := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun q _ => ((Real.hasDerivAt_exp q).const_mul 2).hasDerivWithinAt) hinj.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _))] using hi.symm

def watsonLogP (p : ℝ × ℝ) : ℝ := 2 * Real.exp ((p.1 + p.2) / 2)
def watsonLogD (p : ℝ × ℝ) : ℝ := Real.exp p.1 - Real.exp p.2
def watsonLogJacobian (p : ℝ × ℝ) : ℝ :=
  watsonLogP p * (Real.exp p.1 + Real.exp p.2) / 2

lemma watsonLogP_sumDifference (q t : ℝ) :
    watsonLogP (logSumDifference (q, t)) = 2 * Real.exp q := by
  simp only [watsonLogP, logSumDifference]
  congr 2
  ring

lemma watsonLogD_sumDifference (q t : ℝ) :
    watsonLogD (logSumDifference (q, t)) = 2 * Real.exp q * Real.sinh t := by
  simp only [watsonLogD, logSumDifference, Real.exp_add, Real.exp_sub, Real.sinh_eq]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  ring

lemma watsonLogJacobian_sumDifference (q t : ℝ) :
    watsonLogJacobian (logSumDifference (q, t)) =
      (1 / 2 : ℝ) * ((2 * Real.exp q) * ((2 * Real.exp q) * Real.cosh t)) := by
  rw [watsonLogJacobian, watsonLogP_sumDifference]
  simp only [logSumDifference, Real.exp_add, Real.exp_sub, Real.cosh_eq]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  ring

/-- The exact change from logarithmic heights to the physical Watson product variables. -/
theorem integral_watson_log_coordinates (F : ℝ × ℝ → E)
    (hc : Continuous (fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p)))
    (hi : Integrable (fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p))) :
    (∫ p : ℝ × ℝ, watsonLogJacobian p • F (watsonLogP p, watsonLogD p)) =
      ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, F (P, d) := by
  let f : ℝ × ℝ → E := fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p)
  have hs := integral_logSumDifference hc
  have his := integrable_logSumDifference hi
  have hprod := integral_prod (f := fun p : ℝ × ℝ => f (logSumDifference p)) his
  rw [← Measure.volume_eq_prod] at hprod
  have he : (∫ p, f (logSumDifference p)) =
      (1 / 2 : ℝ) • ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, F (P, d) := by
    rw [hprod, ← integral_scaled_exp (fun P => ∫ d : ℝ, F (P, d)), ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only
    rw [← integral_scaled_sinh (fun d => F (2 * Real.exp q, d))
        (P := 2 * Real.exp q) (by positivity),
      ← integral_smul, ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp only [f]
    rw [watsonLogP_sumDifference, watsonLogD_sumDifference,
      watsonLogJacobian_sumDifference, smul_smul, smul_smul]
    congr 1
    ring
  rw [he] at hs
  exact (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hs.symm

end
end Erdos287.DoubleHeight
