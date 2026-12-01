import Erdos287.KuznetsovRadial.SameSignDilatedFifth
import Erdos287.KuznetsovRadial.CutoffSpectralTail

/-! One summable regular spectral budget for both actual physical and Watson cutoffs. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def sameSignCutoffFifthBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℝ :=
  (Real.pi / 2 * sameSignDilationFifthBudget g hY) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

lemma sameSignCutoffFifthBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    0 ≤ sameSignCutoffFifthBudget g hY := by
  exact mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

theorem sameSignCutoffDITestProfile_regular_fifth_bound (q : C(KSpace, ℝ)) {Y R D : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hR : 1 ≤ R)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q (cutoffVolterraSource g hY R) D r‖ ≤
      sameSignCutoffFifthBudget g hY * fifthRegularSurfaceWeight (q r) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hlφ := Real.exp_pos (-2 * R)
  have hcut : ∀ P, (cutoffVolterraSource g hY R) P ≠ 0 → Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  have hi := integrable_kTestProfile_dilation_average q hφ hlφ hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hlφ hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest (cutoffVolterraSource g hY R) (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest (cutoffVolterraSource g hY R) (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let C := (Real.pi / 2 * sameSignDilationFifthBudget g hY) * fifthRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (sameSignDilationFifthBudget_nonneg g hY))
    (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_cutoffVolterraSource_regular_fifth_bound q g hY hR (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, sameSignCutoffFifthBudget]; ring


end

end Erdos287.KuznetsovRadial
