import Erdos287.RootDistributionReduction.PoissonPlaneGlobalBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def scaledSourceLogTest {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) : BesselTransform.LogTest Y where
  profile u := c * g.profile u
  smooth := contDiff_const.mul g.smooth
  compact := g.compact.comp_left (mul_zero c)
  window u hu := g.window u (by
    intro hz
    exact hu (by change c * g.profile u = 0; rw [hz, mul_zero]))

theorem scaledSourceLogTest_physical {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) (x : ℝ) :
    (scaledSourceLogTest c g).physical x = c * g.physical x := by
  unfold BesselTransform.LogTest.physical scaledSourceLogTest
  split_ifs <;> simp only [mul_zero]

theorem scaledSourceLogTest_derivativeBudget {Y : ℝ} (c : ℂ) (g : BesselTransform.LogTest Y) :
    BesselTransform.derivativeBudget (scaledSourceLogTest c g) =
      ‖c‖ * BesselTransform.derivativeBudget g := by
  have hD (j : ℕ) (u : ℝ) : iteratedDeriv j (fun v ↦ c * g.profile v) u =
      c * iteratedDeriv j g.profile u :=
    iteratedDeriv_const_mul c (g.smooth.contDiffAt.of_le (by simp))
  simp only [BesselTransform.derivativeBudget, scaledSourceLogTest, hD, norm_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul]

/-- The actual logarithmic source test includes the complete two-dimensional
Mellin density. Its six-derivative norm is the quantity used in the native trace. -/
def poissonMellinSource (r : ℕ) (a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.LogTest Y :=
  scaledSourceLogTest (poissonPlaneDensity r a ξ)
    ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * ξ.re))

theorem poissonMellinSource_physical (r : ℕ) (a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (ξ : ℂ) (x : ℝ) :
    (poissonMellinSource r a Y hY ξ).physical x = poissonPlaneDensity r a ξ *
      ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * ξ.re)).physical x :=
  scaledSourceLogTest_physical _ _ _

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem poissonPlane_source_weighted_pointwise_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ξ : ℂ) :
    N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) * ‖poissonPlaneDensity DICutoff.order a ξ‖ ≤
      N ^ (40 * DITail.omega) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hp := planeFourier_weighted_pointwise (poissonPlaneSchwartz DICutoff.order a) ξ
  have hm := poissonPlane_global_controlMass_M26 (a := a) hN
  have hc : (8 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (8 : ℝ) ≤ 10 ^ 256).trans (fixed_plane_derivative_constant_M26 hN)
  calc
    _ ≤ N ^ (4 * DITail.omega) *
        (8 * planeFourierControlMass (poissonPlaneSchwartz DICutoff.order a) /
          ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      simpa only [poissonPlaneDensity, mul_assoc] using
        mul_le_mul_of_nonneg_left hp (show 0 ≤ N ^ (4 * DITail.omega) by positivity)
    _ ≤ N ^ (4 * DITail.omega) *
        (8 * (N ^ (35 * DITail.omega) / (1 + |a|) ^ 2) /
          ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by gcongr
    _ = (8 * N ^ (39 * DITail.omega)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      rw [show 39 * DITail.omega = 4 * DITail.omega + 35 * DITail.omega by ring, Real.rpow_add hN0]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (N ^ DITail.omega * N ^ (39 * DITail.omega)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

/-- The source's full pointwise Mellin derivative budget, at every frequency. -/
theorem poissonMellinSource_derivativeBudget_M26 {N a Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (poissonMellinSource DICutoff.order a Y hY ξ) ≤
      N ^ (40 * DITail.omega) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hN0 := pos_of_M26_quarter_le hN
  rw [poissonMellinSource, scaledSourceLogTest_derivativeBudget]
  apply (mul_le_mul_of_nonneg_left (poissonBumpLogTest_mellin_budget_M26 hN hY ξ.re)
    (norm_nonneg _)).trans
  simpa only [mul_comm, mul_left_comm, mul_assoc] using poissonPlane_source_weighted_pointwise_M26 (a := a) hN ξ

/-- The natural length gain in source (6), including P0<1. -/
theorem poissonMellinSource_natural_budget_M26 {N P₀ P Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hP₀ : 0 < P₀) (hP : 0 < P)
    (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (poissonMellinSource DICutoff.order (P / P₀) Y hY ξ) ≤
      N ^ (40 * DITail.omega) * min 1 ((P₀ / P) ^ 2) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (poissonMellinSource_derivativeBudget_M26 hN hY ξ).trans
  calc
    _ = (N ^ (40 * DITail.omega) * ((1 + |P / P₀|) ^ 2)⁻¹) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (natural_frequency_gain_le hP₀ hP) (by positivity)) (by positivity)

theorem poissonPlane_global_source_natural_budget_M26 {N P₀ P : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hP₀ : 0 < P₀) (hP : 0 < P) :
    (∫ ξ : ℂ, N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖poissonPlaneDensity DICutoff.order (P / P₀) ξ‖) ≤
        N ^ (40 * DITail.omega) * min 1 ((P₀ / P) ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (poissonPlane_global_source_budget_M26 hN).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (natural_frequency_gain_le hP₀ hP) (by positivity)

end

end Erdos287.PairPrimeMoment
