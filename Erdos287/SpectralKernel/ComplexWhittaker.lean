import Erdos287.SpectralKernel.WhittakerTail
import Erdos287.BesselConnection.Connection

/-! Genuine complex-order Bessel solutions of the physical horocycle equation. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def complexWhittaker (ν : ℂ) (a y : ℝ) : ℂ :=
  (y ^ (1 / 2 : ℝ) : ℝ) * BesselTransform.K ν (a * y)

def complexWhittakerDerivative (ν : ℂ) (a y : ℝ) : ℂ :=
  (y ^ (1 / 2 : ℝ) : ℝ) * (BesselTransform.K ν (a * y) / (2 * (y : ℂ)) +
    (a : ℂ) * BesselConnection.firstDerivative ν (a * y))

def complexWhittakerSecond (ν : ℂ) (a y : ℝ) : ℂ :=
  (y ^ (1 / 2 : ℝ) : ℝ) * (-BesselTransform.K ν (a * y) / (4 * (y : ℂ) ^ 2) +
    (a : ℂ) * BesselConnection.firstDerivative ν (a * y) / (y : ℂ) +
    (a : ℂ) ^ 2 * BesselConnection.secondDerivative ν (a * y))

theorem hasDerivAt_complexWhittaker (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (complexWhittaker ν a) (complexWhittakerDerivative ν a y) y := by
  have hK := (BesselConnection.hasDerivAt_K ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have h := (hasDerivAt_halfPower hy).ofReal_comp.mul hK
  convert! h using 1
  dsimp [complexWhittakerDerivative]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.real_smul, mul_one]
  ring

theorem hasDerivAt_complexWhittakerDerivative (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (complexWhittakerDerivative ν a) (complexWhittakerSecond ν a y) y := by
  have hK := (BesselConnection.hasDerivAt_K ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hD := (BesselConnection.hasDerivAt_firstDerivative ν (mul_pos ha hy)).scomp y ((hasDerivAt_id y).const_mul a)
  have hY : HasDerivAt (fun y : ℝ => (2 : ℂ) * (y : ℂ)) 2 y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using!
      Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ)
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQ := hK.div hY (mul_ne_zero (by norm_num) hyc)
  have h := (hasDerivAt_halfPower hy).ofReal_comp.mul (hQ.add (hD.const_mul (a : ℂ)))
  convert! h using 1
  dsimp [complexWhittakerSecond]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.real_smul, mul_one]
  field_simp
  ring

theorem complexWhittaker_eigen_equation (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (y : ℂ) ^ 2 * complexWhittakerSecond ν a y +
      (1 / 4 - ν ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * complexWhittaker ν a y = 0 := by
  have hK := BesselConnection.K_bessel_equation ν (mul_pos ha hy)
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have heq : (y : ℂ) ^ 2 * complexWhittakerSecond ν a y +
      (1 / 4 - ν ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2) * complexWhittaker ν a y =
      ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (((a * y : ℝ) : ℂ) ^ 2 * BesselConnection.secondDerivative ν (a * y) +
          ((a * y : ℝ) : ℂ) * BesselConnection.firstDerivative ν (a * y) -
          (((a * y : ℝ) : ℂ) ^ 2 + ν ^ 2) * BesselTransform.K ν (a * y)) := by
    dsimp only [complexWhittakerSecond, complexWhittaker]
    push_cast
    field_simp [hyc]
    ring
  rw [heq, hK, mul_zero]

lemma norm_complex_firstDerivative_le (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖BesselConnection.firstDerivative ν x‖ ≤ K (|ν.re| + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖BesselConnection.firstIntegrand ν x v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ K (|ν.re| + 1) x := by
      apply integral_mono_ae (BesselConnection.integrable_firstIntegrand ν hx).norm
        (integrable_integrand (|ν.re| + 1) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact BesselConnection.norm_firstIntegrand_le ν le_rfl hv

lemma norm_complexWhittaker_le (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ‖complexWhittaker ν a y‖ ≤ whittaker ν.re a y := by
  rw [complexWhittaker, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  exact mul_le_mul_of_nonneg_left (BesselTransform.norm_K_le_realK ν (mul_pos ha hy))
    (Real.rpow_nonneg hy.le _)

lemma norm_complexWhittakerDerivative_le (ν : ℂ) {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) :
    ‖complexWhittakerDerivative ν a y‖ ≤ whittaker ν.re a y + a * whittaker (|ν.re| + 1) a y := by
  have hy0 : 0 < y := by linarith
  have hK := BesselTransform.norm_K_le_realK ν (mul_pos ha hy0)
  have hD := norm_complex_firstDerivative_le ν (mul_pos ha hy0)
  have hdivide : ‖BesselTransform.K ν (a * y)‖ / (2 * y) ≤ ‖BesselTransform.K ν (a * y)‖ :=
    div_le_self (norm_nonneg _) (by linarith)
  rw [complexWhittakerDerivative, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  calc
    _ ≤ y ^ (1 / 2 : ℝ) * (‖BesselTransform.K ν (a * y) / (2 * (y : ℂ))‖ +
        ‖(a : ℂ) * BesselConnection.firstDerivative ν (a * y)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hy0.le _)
    _ = y ^ (1 / 2 : ℝ) * (‖BesselTransform.K ν (a * y)‖ / (2 * y) +
        a * ‖BesselConnection.firstDerivative ν (a * y)‖) := by
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        abs_of_pos hy0, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    _ ≤ _ := by
      have hd := mul_le_mul_of_nonneg_left hD ha.le
      have hh : ‖BesselTransform.K ν (a * y)‖ / (2 * y) +
          a * ‖BesselConnection.firstDerivative ν (a * y)‖ ≤ K ν.re (a * y) + a * K (|ν.re| + 1) (a * y) := by
        linarith
      have hp := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hy0.le (1 / 2 : ℝ))
      simpa only [whittaker, mul_add, mul_assoc, mul_left_comm a] using hp

end

end Erdos287.SpectralKernel
