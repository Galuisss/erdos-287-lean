import Erdos287.KuznetsovRadial.CutoffDITest
import Erdos287.KuznetsovRadial.DilationDecay
import Erdos287.KuznetsovRadial.WatsonCutoffMoment
import Erdos287.SpectralProbe.DecayingWeight

/-! One uniform regular spectral majorant for removing the genuine Watson cutoff. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma diTestProfile_regular_eq (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U)
    (r : KSpace) (hr : 1 / 4 ≤ q r) :
    diTestProfile q φ r = (Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) : ℝ) •
      oppositeSignTransform φ ((Real.sqrt (q r - 1 / 4) : ℝ) : ℂ) := by
  rw [diTestProfile_apply q hφ hl hcut r, oppositeSignTransform, spectralOrder_of_ge hr]
  have hord : 2 * ((Real.sqrt (q r - 1 / 4) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sqrt (q r - 1 / 4) : ℂ) := by ring
  rw [hord, Complex.real_smul]
  have hcosh : Complex.cosh ((Real.pi : ℂ) * (Real.sqrt (q r - 1 / 4) : ℂ)) =
      (Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  rw [hcosh]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hscalar (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
      a / (2 * b) * ((4 / a) * b) = 2 := by field_simp; ring
  rw [← mul_assoc, hscalar _ _ hπ hc]

lemma inverseWatsonRoot_div_le {D : ℝ} (hD : 1 ≤ D) (s : ℝ) :
    inverseWatsonRoot (s / D) ≤ 1 + |s| := by
  have hD0 : 0 < D := by linarith
  have habs : |s / D| ≤ |s| := by
    rw [abs_div, abs_of_pos hD0]
    exact (div_le_self (abs_nonneg s) hD)
  have hsq : (s / D) ^ 2 ≤ |s| ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (s / D)) habs 2
  unfold inverseWatsonRoot
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg s]⟩

lemma diTestProfile_dilate_regular_bound (q : C(KSpace, ℝ)) {Y l : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest g.physical s) r‖ ≤
      (Real.pi / 2 * dilationDecayConstant g l) * inverseWatsonRoot s ^ 6 *
        SpectralProbe.decayingRegularSurfaceWeight (q r) := by
  have hφ := SpectralProbe.logTest_physical_continuous g hY
  have hcut : ∀ P, g.physical P ≠ 0 → Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    fun P hP => ⟨(SpectralProbe.logTest_physical_support g hY hP).1,
      (SpectralProbe.logTest_physical_support g hY hP).2.1⟩
  have hroot := inverseWatsonRoot_pos s
  have hscaled := dilateDITest_support hcut s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (div_pos (Real.exp_pos _) hY) hroot) hscaled r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left (oppositeSignTransform_dilate_bound g hl hlower s
    (Real.sqrt (q r - 1 / 4)))
      (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  have hs := Real.sqrt_nonneg (q r - 1 / 4)
  rw [abs_of_nonneg hs] at hh
  convert hh using 1 <;>
    simp only [SpectralProbe.decayingRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight,
      div_eq_mul_inv] <;> ring

def cutoffDecayBudget {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (Real.pi / 2 * dilationDecayConstant g l) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

theorem cutoffDITestProfile_regular_bound (q : C(KSpace, ℝ)) {Y l D : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q g.physical D r‖ ≤
      cutoffDecayBudget g l * SpectralProbe.decayingRegularSurfaceWeight (q r) := by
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
  let C := (Real.pi / 2 * dilationDecayConstant g l) * SpectralProbe.decayingRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (dilationDecayConstant_nonneg g hl))
    (SpectralProbe.decayingRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_regular_bound q g hY hl hlower (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, cutoffDecayBudget]; ring

end

end Erdos287.KuznetsovRadial
