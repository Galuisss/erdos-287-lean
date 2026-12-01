import Erdos287.KuznetsovRadial.CutoffDecay
import Erdos287.KuznetsovRadial.DilationFifthDecay

/-! Uniform summable spectral tails for the genuine cutoff DI multipliers. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def fifthRegularSurfaceWeight (r : ℝ) : ℝ :=
  SpectralProbe.regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4)) ^ 5

lemma fifthRegularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ fifthRegularSurfaceWeight r :=
  div_nonneg (SpectralProbe.regularSurfaceWeight_nonneg r) (by positivity)

lemma fifthRegularSurfaceWeight_eq (r : ℝ) :
    fifthRegularSurfaceWeight r = SpectralProbe.decayingRegularSurfaceWeight r /
      (1 + Real.sqrt (r - 1 / 4)) := by
  unfold fifthRegularSurfaceWeight SpectralProbe.decayingRegularSurfaceWeight
  rw [div_div]
  congr 1

lemma diTestProfile_dilate_regular_fifth_bound (q : C(KSpace, ℝ)) {Y l : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest g.physical s) r‖ ≤
      (Real.pi / 2 * dilationFifthDecayConstant g l) * inverseWatsonRoot s ^ 6 *
        fifthRegularSurfaceWeight (q r) := by
  have hφ := SpectralProbe.logTest_physical_continuous g hY
  have hcut : ∀ P, g.physical P ≠ 0 → Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    fun P hP => ⟨(SpectralProbe.logTest_physical_support g hY hP).1,
      (SpectralProbe.logTest_physical_support g hY hP).2.1⟩
  have hroot := inverseWatsonRoot_pos s
  have hscaled := dilateDITest_support hcut s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (div_pos (Real.exp_pos _) hY) hroot) hscaled r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left (oppositeSignTransform_dilate_fifth_bound g hl hlower s
    (Real.sqrt (q r - 1 / 4)))
      (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  have hs := Real.sqrt_nonneg (q r - 1 / 4)
  rw [abs_of_nonneg hs] at hh
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight,
      div_eq_mul_inv] <;> ring

def cutoffFifthDecayBudget {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (Real.pi / 2 * dilationFifthDecayConstant g l) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

theorem cutoffDITestProfile_regular_fifth_bound (q : C(KSpace, ℝ)) {Y l D : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q g.physical D r‖ ≤
      cutoffFifthDecayBudget g l * fifthRegularSurfaceWeight (q r) := by
  have hφ := SpectralProbe.logTest_physical_continuous g hY
  have hlφ := div_pos (Real.exp_pos (-10)) hY
  have hcut : ∀ P, g.physical P ≠ 0 → Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    fun P hP => ⟨(SpectralProbe.logTest_physical_support g hY hP).1,
      (SpectralProbe.logTest_physical_support g hY hP).2.1⟩
  have hi := integrable_kTestProfile_dilation_average q hφ hlφ hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hlφ hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest g.physical (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest g.physical (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest g.physical (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let C := (Real.pi / 2 * dilationFifthDecayConstant g l) * fifthRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (dilationFifthDecayConstant_nonneg g hl))
    (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_regular_fifth_bound q g hY hl hlower (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, cutoffFifthDecayBudget]; ring

end

end Erdos287.KuznetsovRadial
