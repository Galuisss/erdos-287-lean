import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap Topology

def typeILogLongCutoff (r : ℕ) (w L R u : ℝ) : ℝ := Real.log u * typeILongCutoff r w L R u

theorem typeILogLongCutoff_contDiff (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) :
    ContDiff ℝ ∞ (typeILogLongCutoff r w L R) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst u
    have he : typeILogLongCutoff r w L R =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hL] with x hx
      rw [typeILogLongCutoff, typeILongCutoff_zero_left r hw hx.le, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (Real.contDiffAt_log.mpr hu).mul (typeILongCutoff_contDiff r w L R).contDiffAt

theorem typeILogLongCutoff_hasCompactSupport (r : ℕ) {w L R : ℝ} (hw : 0 < w) :
    HasCompactSupport (typeILogLongCutoff r w L R) :=
  (typeILongCutoff_hasCompactSupport r hw).mul_left

def typeILogLongSchwartz (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ) (hL : 0 < L) : 𝓢(ℝ, ℂ) :=
  ((typeILogLongCutoff_hasCompactSupport r (L := L) (R := R) hw).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (typeILogLongCutoff_contDiff r (R := R) hw hL))

@[simp] theorem typeILogLongSchwartz_apply (r : ℕ) {w : ℝ} (hw : 0 < w)
    (L R : ℝ) (hL : 0 < L) (u : ℝ) :
    typeILogLongSchwartz r hw L R hL u = (Real.log u : ℂ) * (typeILongCutoff r w L R u : ℂ) := by
  change ((Real.log u * typeILongCutoff r w L R u : ℝ) : ℂ) = _
  exact Complex.ofReal_mul _ _

end

end Erdos287.PairPrimeMoment
