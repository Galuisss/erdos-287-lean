import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.PlaneBudget
import Erdos287.RootDistributionReduction.PoissonMellinSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

/-- The native source of the actual physically twisted Phi. -/
def twistedPoissonMellinSource (r : ℕ) (τ a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.LogTest Y :=
  scaledSourceLogTest (physicalPoissonPlaneDensity r (twistedSchwartzPhi r τ) a ξ)
    ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * ξ.re))

theorem twistedPoissonMellinSource_physical (r : ℕ) (τ a Y : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (ξ : ℂ) (x : ℝ) :
    (twistedPoissonMellinSource r τ a Y hY ξ).physical x =
      physicalPoissonPlaneDensity r (twistedSchwartzPhi r τ) a ξ *
        ((poissonBumpLogTest r Y hY).mellinTwist (-2 * Real.pi * ξ.re)).physical x :=
  scaledSourceLogTest_physical _ _ _

theorem twistedPoissonMellinSource_inverse (r : ℕ) (τ Y a : ℝ)
    (hY : 100 * Real.exp 3 ≤ Y) {x U V : ℝ} (hx : 0 < x)
    (hX : 1 ≤ Y * x ∧ Y * x ≤ Real.exp 2) (hU : U ∈ Icc (1 : ℝ) 2) (hV : V ∈ Icc (1 : ℝ) 2) :
    𝓕 (twistedSchwartzPhi r τ) (a * x * Real.exp ((Real.log U - Real.log V) / 2)) =
      ∫ ξ : ℂ, geometricMellinPhase ξ.im U * geometricMellinPhase (-ξ.im) V *
        (twistedPoissonMellinSource r τ (a / Y) Y hY ξ).physical x := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 3).trans_le hY
  have hi := physicalPoissonPlane_mellin_inverse r (twistedSchwartzPhi r τ) (a / Y) hX hU hV
  have he : a / Y * (Y * x) = a * x := by field_simp
  rw [he] at hi
  apply hi.trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [twistedPoissonMellinSource_physical, poissonBumpLogTest_mellin_physical r Y hY hx hX]
    ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem twistedPoissonPlane_source_pointwise_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) (ξ : ℂ) :
    N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖physicalPoissonPlaneDensity DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a ξ‖ ≤
        N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) /
          ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hp := planeFourier_weighted_pointwise
    (physicalPoissonPlaneSchwartz DICutoff.order (twistedSchwartzPhi DICutoff.order τ) a) ξ
  have hm := twistedPoissonPlane_global_controlMass_M26 (a := a) hN τ
  have hc : (8 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (8 : ℝ) ≤ 10 ^ 256).trans (fixed_plane_derivative_constant_M26 hN)
  calc
    _ ≤ N ^ (4 * DITail.omega) *
        (8 * planeFourierControlMass (physicalPoissonPlaneSchwartz DICutoff.order
          (twistedSchwartzPhi DICutoff.order τ) a) / ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      simpa only [physicalPoissonPlaneDensity, mul_assoc] using
        mul_le_mul_of_nonneg_left hp (show 0 ≤ N ^ (4 * DITail.omega) by positivity)
    _ ≤ N ^ (4 * DITail.omega) *
        (8 * (N ^ (35 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2) /
          ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by gcongr
    _ = 8 * (N ^ (39 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
      rw [show 39 * DITail.omega = 4 * DITail.omega + 35 * DITail.omega by ring, Real.rpow_add hN0]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ N ^ DITail.omega * (N ^ (39 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ)) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = _ := by
      rw [show 40 * DITail.omega = DITail.omega + 39 * DITail.omega by ring, Real.rpow_add hN0]
      ring

theorem twistedPoissonMellinSource_derivativeBudget_M26 {N a Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (twistedPoissonMellinSource DICutoff.order τ a Y hY ξ) ≤
      N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) /
        ((1 + |a|) ^ 2 * ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2))) := by
  have hN0 := pos_of_M26_quarter_le hN
  rw [twistedPoissonMellinSource, scaledSourceLogTest_derivativeBudget]
  apply (mul_le_mul_of_nonneg_left (poissonBumpLogTest_mellin_budget_M26 hN hY ξ.re)
    (norm_nonneg _)).trans
  simpa only [mul_comm, mul_left_comm, mul_assoc] using twistedPoissonPlane_source_pointwise_M26 (a := a) hN τ ξ

/-- The actual all-frequency twisted source retains min(1,(P0/P)^2), including P0<1. -/
theorem twistedPoissonMellinSource_natural_budget_M26 {N P₀ P Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (τ : ℝ) (hP₀ : 0 < P₀) (hP : 0 < P)
    (hY : 100 * Real.exp 3 ≤ Y) (ξ : ℂ) :
    BesselTransform.derivativeBudget (twistedPoissonMellinSource DICutoff.order τ (P / P₀) Y hY ξ) ≤
      N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (twistedPoissonMellinSource_derivativeBudget_M26 hN τ hY ξ).trans
  calc
    _ = (N ^ (40 * DITail.omega) * (1 + |τ|) ^ (12 : ℕ) * ((1 + |P / P₀|) ^ 2)⁻¹) /
        ((1 + ξ.re ^ 2) * (1 + ξ.im ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (natural_frequency_gain_le hP₀ hP) (by positivity)) (by positivity)

end

end Erdos287.PairPrimeMoment
