import Erdos287.KuznetsovRadial.SameSignOrderSource
import Erdos287.TauCetiPort.Complex.ParametricHolomorphy
import Mathlib.Analysis.Complex.Convex

/-! Holomorphy of the genuine hyperbolic source integral in its native order strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def nativeSourceOrderStrip : Set ℂ := {ν | |ν.re| < 1}

lemma isOpen_nativeSourceOrderStrip : IsOpen nativeSourceOrderStrip :=
  isOpen_lt Complex.continuous_re.abs continuous_const

lemma convex_nativeSourceOrderStrip : Convex ℝ nativeSourceOrderStrip := by
  have hs : nativeSourceOrderStrip = {ν : ℂ | -1 < ν.re} ∩ {ν : ℂ | ν.re < 1} := by
    ext ν
    simp only [nativeSourceOrderStrip, mem_ofPred_eq, mem_inter_iff, abs_lt]
  rw [hs]
  exact (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)

lemma isPreconnected_nativeSourceOrderStrip : IsPreconnected nativeSourceOrderStrip :=
  convex_nativeSourceOrderStrip.isPreconnected

theorem differentiableAt_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : ν ∈ nativeSourceOrderStrip) :
    DifferentiableAt ℂ (complexOrderSource g) ν := by
  let F := physicalCosineSchwartz g hY
  let bound : ℝ → ℝ := fun u => (4 * SchwartzMap.seminorm ℂ 2 0 F) * Real.exp (-|u|)
  have hb : Integrable bound := by
    simpa only [bound, neg_one_mul] using
      (integrable_exp_neg_abs (a := 1) (by norm_num)).const_mul
        (4 * SchwartzMap.seminorm ℂ 2 0 F)
  change DifferentiableAt ℂ (fun w => ∫ u : ℝ,
    Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) ν
  apply (Erdos287.TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    (U := nativeSourceOrderStrip) (bound := bound) isOpen_nativeSourceOrderStrip hν
    (fun w hw => (integrable_complexOrderSource g hY (le_of_lt hw)).aestronglyMeasurable)
    (Eventually.of_forall fun u w hw => ?_) hb
    (Eventually.of_forall fun u => ?_)).differentiableAt
  · simpa only [bound, F, schwartzCoshVector, physicalCosineSchwartz_apply] using
      norm_exp_mul_schwartzCoshVector_le F (le_of_lt hw) u
  · exact (show Differentiable ℂ (fun w : ℂ =>
      Complex.exp (w * (u : ℂ)) * physicalCosineSource g (Real.cosh u)) by
        fun_prop).differentiableOn

theorem analyticOnNhd_complexOrderSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    AnalyticOnNhd ℂ (complexOrderSource g) nativeSourceOrderStrip := by
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_nativeSourceOrderStrip).2
  intro ν hν
  exact (differentiableAt_complexOrderSource g hY hν).differentiableWithinAt

end

end Erdos287.KuznetsovRadial
