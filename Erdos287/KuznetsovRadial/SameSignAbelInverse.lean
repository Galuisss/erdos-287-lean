import Erdos287.KuznetsovRadial.SameSignAbelRadialMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine high-radius Abel inversion for the actual source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def hankelTailMass {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s

theorem integrable_twiceAbelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun t : ℝ => physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))) := by
  have hi := ((integrable_doubleHankelAbelRow g hY hq).integral_prod_left).const_mul ((2 : ℂ)⁻¹)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [doubleHankelAbelRow_integral_inner g hY q t]
    field_simp)

theorem hasDerivAt_hankelTailMass {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (hankelTailMass g) (-((q : ℂ) * hankelSourceTransform g q)) q := by
  let F : ℝ → ℂ := fun s => (s : ℂ) * hankelSourceTransform g s
  let b : ℝ := q / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbq : b < q := by dsimp [b]; linarith
  have hF : Continuous F := Complex.continuous_ofReal.mul (continuous_hankelSourceTransform g hY)
  have hi : IntegrableOn F (Ioi b) :=
    (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hb.le)
  have he : hankelTailMass g =ᶠ[𝓝 q] (fun r : ℝ => hankelTailMass g b - ∫ s : ℝ in b..r, F s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hbq] with r hr
    have hh := intervalIntegral.integral_Ioi_sub_Ioi hi hr.le
    change hankelTailMass g b - hankelTailMass g r = ∫ s : ℝ in b..r, F s at hh
    linear_combination -hh
  have hd := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable b q)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  exact (hd.const_sub (hankelTailMass g b)).congr_of_eventuallyEq he

/-- Derivative of the actual twice-Abel source recovers the high-radius native Hankel density. -/
theorem hasDerivAt_twiceAbelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    HasDerivAt (twiceAbelSource g) (-(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q) q := by
  have he : twiceAbelSource g =ᶠ[𝓝 q] (fun r : ℝ => (Real.pi : ℂ) * hankelTailMass g r) := by
    filter_upwards [isOpen_Ioi.mem_nhds hq] with r hr
    exact twiceAbelSource_eq_hankelTail g hY hr.le
  have hd := ((hasDerivAt_hankelTailMass g hY (lt_trans zero_lt_one hq)).const_mul (Real.pi : ℂ)).congr_of_eventuallyEq he
  convert! hd using 1
  ring

theorem hankelSourceTransform_eq_twiceAbel_deriv {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q =
      -(1 / ((Real.pi : ℂ) * (q : ℂ))) * deriv (twiceAbelSource g) q := by
  rw [(hasDerivAt_twiceAbelSource g hY hq).deriv]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end

end Erdos287.KuznetsovRadial
