import Erdos287.KuznetsovRadial.SameSignTestOrder
import Erdos287.TauCetiPort.Complex.ParametricHolomorphy

/-! Entire order dependence of the actual compact native-J test integral. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

lemma differentiableAt_besselIntegral_order_strip {Y : ℝ} (g : LogTest Y) {ν₀ : ℂ}
    (hν₀ : -(1 / 4 : ℝ) < ν₀.re) : DifferentiableAt ℂ (besselIntegral g) ν₀ := by
  let A := ‖ν₀‖ + 1
  let B := ‖(Complex.Gamma (ν₀ + 1))⁻¹‖ + 1
  let U : Set ℂ := {ν | -(1 / 4 : ℝ) < ν.re ∧ ‖ν‖ < A ∧
    ‖(Complex.Gamma (ν + 1))⁻¹‖ < B}
  have hΓ : Continuous (fun ν : ℂ => ‖(Complex.Gamma (ν + 1))⁻¹‖) := by
    simpa only [one_div, Function.comp_apply, id_eq] using
      ((Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add_const 1)).norm)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hΓ continuous_const))
  have hmem : ν₀ ∈ U := ⟨hν₀, lt_add_one _, lt_add_one _⟩
  let bound : ℝ → ℝ := fun u => (2 * B * Real.exp (A * |u - Real.log 2|)) * ‖g.profile u‖
  have hbi : Integrable bound := by
    have hg := g.smooth.continuous
    have hc : Continuous bound := by dsimp [bound]; fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.norm.mul_left
  have hb : ∀ᵐ u : ℝ, ∀ ν ∈ U,
      ‖Complex.besselJ ν (Real.exp u) * g.profile u‖ ≤ bound u := by
    apply Eventually.of_forall
    intro u ν hν
    by_cases hu : g.profile u = 0
    · simp only [bound, hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_nativeJ_log_uniform g hν.1.le hν.2.1.le hν.2.2.le hu) (norm_nonneg _)
  have hd : ∀ᵐ u : ℝ, DifferentiableOn ℂ
      (fun ν : ℂ => Complex.besselJ ν (Real.exp u) * g.profile u) U := by
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simpa only [hu, mul_zero] using
        (differentiableOn_const (0 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) U)
    · exact ((differentiable_nativeJ_order (Real.exp_pos u) (g.window u hu).2.2).mul_const _).differentiableOn
  exact (TauCetiPort.ComplexIntegral.hasDerivAt_integral_of_dominated_of_differentiableOn
    hU hmem (fun ν hν => (besselIntegral_integrable g ν).aestronglyMeasurable) hb hbi hd).differentiableAt

lemma differentiableAt_besselIntegral_order_lower (N : ℕ) :
    ∀ {Y : ℝ} (g : LogTest Y) (ν : ℂ), -(N : ℝ) - 1 / 4 < ν.re →
      DifferentiableAt ℂ (besselIntegral g) ν := by
  induction N with
  | zero =>
    intro Y g ν hν
    exact differentiableAt_besselIntegral_order_strip g
      (by simpa only [Nat.cast_zero, neg_zero, zero_sub] using hν)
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
    have hp := (ih (inversePhysicalLogTest g) (ν + 1) hν1).comp ν
      (differentiableAt_id.add_const (1 : ℂ))
    have hm := (ih g (ν + 2) hν2).comp ν (differentiableAt_id.add_const (2 : ℂ))
    have hc : DifferentiableAt ℂ (fun z : ℂ => 2 * (z + 1)) ν := by fun_prop
    have he : besselIntegral g = fun z : ℂ => 2 * (z + 1) *
        besselIntegral (inversePhysicalLogTest g) (z + 1) - besselIntegral g (z + 2) :=
      funext (besselIntegral_order_recurrence g)
    rw [he]
    exact (hc.mul hp).sub hm

theorem differentiable_besselIntegral_order {Y : ℝ} (g : LogTest Y) :
    Differentiable ℂ (besselIntegral g) := by
  intro ν
  obtain ⟨N, hN⟩ := exists_nat_gt (-ν.re)
  exact differentiableAt_besselIntegral_order_lower N g ν (by linarith)

theorem analyticAt_besselIntegral_order {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    AnalyticAt ℂ (besselIntegral g) ν := (differentiable_besselIntegral_order g).analyticAt ν

end
end Erdos287.KuznetsovRadial
