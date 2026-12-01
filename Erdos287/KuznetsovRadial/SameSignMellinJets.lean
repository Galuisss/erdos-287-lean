import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Native Schwartz Euler jets give genuine uniformly integrable Mellin derivative moments. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def mellinEulerStep (F : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  F + SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ F)

def mellinEulerJet (F : SchwartzMap ℝ ℂ) : ℕ → SchwartzMap ℝ ℂ
  | 0 => F
  | j + 1 => mellinEulerStep (mellinEulerJet F j)

def mellinLogSource (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) * F (Real.exp u)

lemma mellinEulerStep_apply (F : SchwartzMap ℝ ℂ) (x : ℝ) :
    mellinEulerStep F x = F x + (x : ℂ) * deriv F x := by
  have ht : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.hasTemperateGrowth
  simp only [mellinEulerStep, SchwartzMap.add_apply, SchwartzMap.smulLeftCLM_apply ht,
    SchwartzMap.derivCLM_apply, smul_eq_mul]

lemma mellinLogSource_contDiff (F : SchwartzMap ℝ ℂ) : ContDiff ℝ ∞ (mellinLogSource F) := by
  convert! Real.contDiff_exp.smul ((F.smooth ⊤).comp Real.contDiff_exp) using 1

lemma hasDerivAt_mellinLogSource (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (mellinLogSource F) (mellinLogSource (mellinEulerStep F) u) u := by
  have hF := ((F.smooth ⊤).differentiable (by simp) (Real.exp u)).hasDerivAt
  have hh := (Real.hasDerivAt_exp u).ofReal_comp.mul (hF.scomp u (Real.hasDerivAt_exp u))
  convert hh using 1
  · rfl
  · rw [mellinLogSource, mellinEulerStep_apply]
    simp only [Complex.real_smul, Function.comp_apply]
    ring

lemma iteratedDeriv_mellinLogSource (F : SchwartzMap ℝ ℂ) (j : ℕ) :
    iteratedDeriv j (mellinLogSource F) = mellinLogSource (mellinEulerJet F j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun u => (hasDerivAt_mellinLogSource (mellinEulerJet F j) u).deriv)

def mellinMomentIntegrand (F : SchwartzMap ℝ ℂ) (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (((m : ℝ) - 1 / 2) * u) * ‖mellinLogSource F u‖

lemma mellinMomentIntegrand_eq (F : SchwartzMap ℝ ℂ) (m : ℕ) (u : ℝ) :
    mellinMomentIntegrand F m u = Real.exp (((m : ℝ) + 1 / 2) * u) * ‖F (Real.exp u)‖ := by
  rw [mellinMomentIntegrand, mellinLogSource, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma mellinMomentIntegrand_nonpos_le (F : SchwartzMap ℝ ℂ) (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    mellinMomentIntegrand F m u ≤ SchwartzMap.seminorm ℂ 0 0 F * Real.exp ((1 / 2 : ℝ) * u) := by
  rw [mellinMomentIntegrand_eq]
  have he : Real.exp (((m : ℝ) + 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := by
    apply Real.exp_le_exp.mpr
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hu]
  exact (mul_le_mul he (SchwartzMap.norm_le_seminorm ℂ F _) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

lemma mellinMomentIntegrand_nonneg_le (F : SchwartzMap ℝ ℂ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mellinMomentIntegrand F m u ≤ SchwartzMap.seminorm ℂ (m + 2) 0 F * Real.exp (-u) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F (m + 2) (Real.exp u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hs
  have he : Real.exp (((m : ℝ) + 1 / 2) * u) =
      (Real.exp u) ^ (m + 2) * Real.exp (-(3 / 2 : ℝ) * u) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [mellinMomentIntegrand_eq, he]
  calc
    _ = ((Real.exp u) ^ (m + 2) * ‖F (Real.exp u)‖) * Real.exp (-(3 / 2 : ℝ) * u) := by ring
    _ ≤ SchwartzMap.seminorm ℂ (m + 2) 0 F * Real.exp (-(3 / 2 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (apply_nonneg _ _)

/-- Every polynomial physical moment of every genuine Mellin Euler jet is absolutely integrable. -/
theorem integrable_mellinMomentIntegrand (F : SchwartzMap ℝ ℂ) (m : ℕ) :
    Integrable (mellinMomentIntegrand F m) := by
  have hc : Continuous (mellinMomentIntegrand F m) := by
    exact ((Real.continuous_exp.comp (by fun_prop)).mul (mellinLogSource_contDiff F).continuous.norm)
  have hm : IntegrableOn (mellinMomentIntegrand F m) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul
      (SchwartzMap.seminorm ℂ 0 0 F)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mellinMomentIntegrand; positivity)]
    exact mellinMomentIntegrand_nonpos_le F m hu
  have hp : IntegrableOn (mellinMomentIntegrand F m) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (SchwartzMap.seminorm ℂ (m + 2) 0 F)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mellinMomentIntegrand; positivity)]
    simpa only [neg_one_mul] using mellinMomentIntegrand_nonneg_le F m hu.le
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

theorem integrable_mellinDerivativeMoment (F : SchwartzMap ℝ ℂ) (m j : ℕ) :
    Integrable (fun u : ℝ => Real.exp (((m : ℝ) - 1 / 2) * u) * ‖iteratedDeriv j (mellinLogSource F) u‖) := by
  rw [iteratedDeriv_mellinLogSource]
  exact integrable_mellinMomentIntegrand (mellinEulerJet F j) m

end

end Erdos287.KuznetsovRadial
