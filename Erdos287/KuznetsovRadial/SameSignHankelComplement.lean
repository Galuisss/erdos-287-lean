import Erdos287.KuznetsovRadial.SameSignHankelInversion
import Erdos287.KuznetsovRadial.SameSignHankelLowIntegral

/-! The actual source is its genuine discrete Neumann part plus the high-radius Hankel part. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def hankelContinuousComplement {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ s : ℝ in Ioi 1,
    nativeJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)

lemma integrable_hankelInverse_kernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    IntegrableOn (fun s : ℝ => nativeJNat 0 ((x * s : ℝ) : ℂ) *
      ((s : ℂ) * hankelSourceTransform g s)) (Ioi 0) := by
  have hc : Continuous (fun s : ℝ => nativeJNat 0 ((x * s : ℝ) : ℂ)) := by fun_prop
  exact (integrable_hankelSourceTransform_weight g hY).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun s => norm_nativeJNat_zero_real_le_one (x * s)))

/-- A full actual decomposition of the source into its discrete part and high-radius complement. -/
theorem physical_eq_neumannProjection_add_hankelContinuousComplement {Y : ℝ} (g : LogTest Y)
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x = neumannProjection g x + hankelContinuousComplement g x := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (integrable_hankelInverse_kernel g hY x)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hi := hankelSourceTransform_inverse g hY hx
  have hl := neumannProjection_eq_lowHankelIntegral g hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [hankelContinuousComplement, hl]
  calc
    _ = (x : ℂ) * ∫ s : ℝ in Ioi 0,
        nativeJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
      rw [← hi]
      field_simp
    _ = _ := by linear_combination (x : ℂ) * hsplit

theorem hankelContinuousComplement_eq_physical_sub_neumannProjection {Y : ℝ} (g : LogTest Y)
    (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    hankelContinuousComplement g x = g.physical x - neumannProjection g x := by
  rw [physical_eq_neumannProjection_add_hankelContinuousComplement g hY hx]
  ring

end

end Erdos287.KuznetsovRadial
