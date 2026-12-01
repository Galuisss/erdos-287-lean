import Erdos287.KuznetsovRadial.SameSignCosineFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine native-J order Fourier inversion for actual compact DI tests. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem integrable_sameSignTransform_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (fun t : ℝ => sameSignTransform g.physical (t : ℂ)) := by
  let C : ℝ := Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hD := derivativeBudget_nonneg g
    dsimp [C]
    positivity
  apply (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_sameSignTransform_real g hY).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  have hden : 1 + t ^ 2 ≤ (1 + |t|) ^ 4 := by
    calc
      _ ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|) (by norm_num : 2 ≤ 4)
  apply (sameSignTransform_real_upper g hY).trans
  change C / (1 + |t|) ^ 4 ≤ C * (1 + t ^ 2)⁻¹
  simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_left hC (by positivity : 0 < 1 + t ^ 2) hden

theorem integrable_cosineHeatProfile_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (𝓕 (cosineHeatProfile g)) := by
  have hh := ((integrable_sameSignTransform_real g hY).comp_mul_left' Real.pi_ne_zero).neg
  apply hh.congr
  exact Eventually.of_forall (fun w => (cosineHeatProfile_fourier g hY w).symm)

def sameSignOrderDensity {Y : ℝ} (g : LogTest Y) (t : ℝ) : ℂ :=
  -(1 / Real.pi : ℂ) * sameSignTransform g.physical (t : ℂ)

lemma sameSignOrderDensity_eq_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (t : ℝ) :
    sameSignOrderDensity g t = (1 / Real.pi : ℝ) • 𝓕 (cosineHeatProfile g) (t / Real.pi) := by
  rw [cosineHeatProfile_fourier g hY, show Real.pi * (t / Real.pi) = t by field_simp]
  simp only [sameSignOrderDensity, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem integrable_sameSignOrderDensity {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Integrable (sameSignOrderDensity g) :=
  (integrable_sameSignTransform_real g hY).const_mul _

/-- Native J order inversion, with actual absolute convergence and exact dt/π density. -/
theorem sameSignOrderDensity_inverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    (∫ t : ℝ, sameSignOrderDensity g t *
      Complex.exp ((((2 * t : ℝ) : ℂ) * Complex.I) * (u : ℂ))) = cosineHeatProfile g u := by
  let c : ℝ := Real.pi
  have hc : 0 < c := Real.pi_pos
  let G : ℝ → ℂ := fun t => sameSignOrderDensity g t *
    Complex.exp ((((2 * t : ℝ) : ℂ) * Complex.I) * (u : ℂ))
  have hchange : (∫ t : ℝ, G t) = c • ∫ w : ℝ, G (c * w) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hinv := (integrable_cosineHeatProfile g (lt_of_lt_of_le zero_lt_one hY)).fourierInv_fourier_eq
    (integrable_cosineHeatProfile_fourier g hY) (continuous_cosineHeatProfile g).continuousAt (v := u)
  calc
    _ = c • ∫ w : ℝ, G (c * w) := hchange
    _ = ∫ w : ℝ, Complex.exp ((((2 * c * (w * u) : ℝ) : ℂ)) * Complex.I) *
        𝓕 (cosineHeatProfile g) w := by
      have heq (w : ℝ) : G (c * w) = (1 / c : ℝ) •
          (Complex.exp ((((2 * c * (w * u) : ℝ) : ℂ)) * Complex.I) * 𝓕 (cosineHeatProfile g) w) := by
        dsimp only [G]
        rw [sameSignOrderDensity_eq_fourier g hY]
        change ((1 / c : ℝ) • 𝓕 (cosineHeatProfile g) (c * w / c)) *
          Complex.exp ((((2 * (c * w) : ℝ) : ℂ) * Complex.I) * (u : ℂ)) = _
        rw [mul_div_cancel_left₀ _ hc.ne']
        have he : Complex.exp ((((2 * (c * w) : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
            Complex.exp ((((2 * c * (w * u) : ℝ) : ℂ)) * Complex.I) := by congr 1; push_cast; ring
        rw [he, Complex.real_smul, Complex.real_smul]
        ring
      simp_rw [heq]
      rw [integral_smul, smul_smul, one_div, mul_inv_cancel₀ hc.ne', one_smul]
    _ = _ := by
      simpa only [Real.fourierInv_eq', RCLike.inner_apply, conj_trivial, smul_eq_mul,
        c, mul_comm, mul_left_comm, mul_assoc] using hinv

theorem sameSignTransform_order_inverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    (∫ t : ℝ, sameSignTransform g.physical (t : ℂ) *
      Complex.exp ((((2 * t : ℝ) : ℂ) * Complex.I) * (u : ℂ))) =
        -(Real.pi : ℂ) * physicalCosineSource g (Real.cosh u) := by
  have hh := sameSignOrderDensity_inverse g hY u
  simp only [sameSignOrderDensity, mul_assoc] at hh
  rw [integral_const_mul] at hh
  have he := congrArg (fun z : ℂ => -(Real.pi : ℂ) * z) hh
  convert! he using 1
  field_simp
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by congr 1; congr 1; ring)

end

end Erdos287.KuznetsovRadial
