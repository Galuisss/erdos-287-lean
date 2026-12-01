import Erdos287.KuznetsovRadial.SameSignOrderAnalytic
import Erdos287.BesselTransform.Holomorphic

/-! Actual compact source J averages are continuous at every complex order. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology ContDiff

set_option maxHeartbeats 1800000

lemma norm_nativeJ_log_uniform {Y : ℝ} (g : LogTest Y) {ν : ℂ} {A B : ℝ}
    (hν : -(1 / 4 : ℝ) ≤ ν.re) (hA : ‖ν‖ ≤ A) (hB : ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B)
    {u : ℝ} (hu : g.profile u ≠ 0) :
    ‖Complex.besselJ ν (Real.exp u)‖ ≤ 2 * B * Real.exp (A * |u - Real.log 2|) := by
  have hx := Real.exp_pos u
  have hx' := (g.window u hu).2.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hR : ‖1 + R (Real.exp u) ν‖ ≤ 2 := by
    have hh := (norm_add_le (1 : ℂ) (R (Real.exp u) ν)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' hν))
    norm_num only [norm_one] at hh
    have hs := small_argument_sq hx.le hx'
    linarith
  have hp : ‖(((Real.exp u : ℝ) : ℂ) / 2) ^ ν‖ = Real.exp (ν.re * (u - Real.log 2)) := by
    rw [show ((Real.exp u : ℂ) / 2) = ((Real.exp u / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_div hx.ne' (by norm_num), Real.log_exp]
    congr 1
    ring
  have hexp : Real.exp (ν.re * (u - Real.log 2)) ≤ Real.exp (A * |u - Real.log 2|) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |ν.re * (u - Real.log 2)| := le_abs_self _
      _ = |ν.re| * |u - Real.log 2| := abs_mul _ _
      _ ≤ ‖ν‖ * |u - Real.log 2| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm ν) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  rw [besselJ_eq_orderJ hν, orderJ, norm_mul, norm_mul, hp]
  calc
    _ ≤ (Real.exp (A * |u - Real.log 2|) * B) * 2 :=
      mul_le_mul (mul_le_mul hexp hB (norm_nonneg _) (Real.exp_pos _).le) hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma continuousAt_besselIntegral_order_strip {Y : ℝ} (g : LogTest Y) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : ContinuousAt (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  have hi : ContinuousAt (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) ν₀ :=
    ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm).continuousAt
  have hb : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖(Complex.Gamma (ν + 1))⁻¹‖ ≤ B :=
    (hi.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have ha : ∀ᶠ ν : ℂ in 𝓝 ν₀, ‖ν‖ ≤ A :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => h.le)
  have hre : ∀ᶠ ν : ℂ in 𝓝 ν₀, -(1 / 4 : ℝ) < ν.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hν₀
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u : ℝ => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ν => (besselIntegral_integrable g ν).aestronglyMeasurable)
  · filter_upwards [ha, hb, hre] with ν hνA hνB hνre
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_nativeJ_log_uniform g hνre.le hνA hνB hu) (norm_nonneg _)
  · have hg := g.smooth.continuous
    have hc : Continuous (fun u : ℝ => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖) := by fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuousAt_const
    exact ((differentiable_nativeJ_order (Real.exp_pos u) (g.window u hu).2.2).continuous.continuousAt).mul continuousAt_const

def inversePhysicalLogTest {Y : ℝ} (g : LogTest Y) : LogTest Y where
  profile u := (Real.exp (-u) : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.exp)).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro h; exact hu (by simp only [h, mul_zero]))

lemma besselIntegral_order_recurrence {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    besselIntegral g ν = (2 * (ν + 1)) * besselIntegral (inversePhysicalLogTest g) (ν + 1) -
      besselIntegral g (ν + 2) := by
  unfold besselIntegral
  rw [← integral_const_mul, ← integral_sub
    ((besselIntegral_integrable (inversePhysicalLogTest g) (ν + 1)).const_mul (2 * (ν + 1)))
      (besselIntegral_integrable g (ν + 2))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest]
  rw [nativeJ_order_recurrence ν (Real.exp u) (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    Real.exp_neg, Complex.ofReal_inv]
  simp only [div_eq_mul_inv]
  ring

lemma continuousAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {Y : ℝ} (g : LogTest Y) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re → ContinuousAt (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro Y g ν hν
    exact continuousAt_besselIntegral_order_strip g (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
  | succ N ih =>
    intro Y g ν hν
    have hν1 : -(N : ℝ) - 1 / 4 < (ν + 1).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 1
      push_cast at hν
      linarith
    have hν2 : -(N : ℝ) - 1 / 4 < (ν + 2).re := by
      change -(N : ℝ) - 1 / 4 < ν.re + 2
      push_cast at hν
      linarith
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp (f := fun z : ℂ => z + 1) (x := ν) (by fun_prop)
    have hm := (ih g (ν + 2) hν2).comp (f := fun z : ℂ => z + 2) (x := ν) (by fun_prop)
    have hc : ContinuousAt (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

theorem continuous_besselIntegral_order {Y : ℝ} (g : LogTest Y) : Continuous (besselIntegral g) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact continuousAt_besselIntegral_order_lower N g ν (by linarith)

end

end Erdos287.KuznetsovRadial
