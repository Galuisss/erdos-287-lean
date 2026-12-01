import Erdos287.KuznetsovRadial.InverseWatsonBounds
import Erdos287.KuznetsovRadial.FourierJets
import Mathlib.Analysis.Fourier.Inversion

/-! A genuine product inverse for the order-doubled DI K kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def watsonLeftArgument (p d : ℝ) : ℝ := (Real.sqrt (p ^ 2 + d ^ 2) + d) / 2
def watsonRightArgument (p d : ℝ) : ℝ := (Real.sqrt (p ^ 2 + d ^ 2) - d) / 2

lemma watson_product_arguments {p : ℝ} (hp : 0 < p) (d : ℝ) :
    0 < watsonLeftArgument p d ∧ 0 < watsonRightArgument p d ∧
      2 * Real.sqrt (watsonLeftArgument p d * watsonRightArgument p d) = p ∧
      watsonLeftArgument p d - watsonRightArgument p d = d := by
  have hsq := Real.sq_sqrt (show 0 ≤ p ^ 2 + d ^ 2 by positivity)
  have hr := Real.sqrt_nonneg (p ^ 2 + d ^ 2)
  have habs : |d| < Real.sqrt (p ^ 2 + d ^ 2) := by
    nlinarith [sq_abs d, abs_nonneg d, sq_pos_of_pos hp]
  have hL : 0 < watsonLeftArgument p d := by
    unfold watsonLeftArgument
    linarith [neg_abs_le d]
  have hR : 0 < watsonRightArgument p d := by
    unfold watsonRightArgument
    linarith [le_abs_self d]
  have hprod : watsonLeftArgument p d * watsonRightArgument p d = p ^ 2 / 4 := by
    unfold watsonLeftArgument watsonRightArgument
    nlinarith
  refine ⟨hL, hR, ?_, ?_⟩
  · rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]
    norm_num <;> ring
  · unfold watsonLeftArgument watsonRightArgument
    ring

/-- The native Watson product is the actual Fourier transform of one explicit scalar kernel. -/
theorem integral_inverseWatsonKernel_phase (ν : ℂ) {p : ℝ} (hp : 0 < p) (d : ℝ) :
    (∫ s : ℝ, inverseWatsonKernel ν p s * Complex.exp (Complex.I * ((d * s : ℝ) : ℂ))) =
      BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d) := by
  obtain ⟨hL, hR, hprod, hdiff⟩ := watson_product_arguments hp d
  rw [← integral_watsonProductKernel ν hL hR,
    ← integral_comp_sinh (fun s : ℝ => inverseWatsonKernel ν p s *
      Complex.exp (Complex.I * ((d * s : ℝ) : ℂ)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [inverseWatsonKernel, inverseWatsonRoot, sqrt_one_add_sinh_sq,
    watsonProductKernel, hprod, hdiff, Complex.real_smul]
  have hcu : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  field_simp

theorem inverseWatsonKernel_fourier (ν : ℂ) {p : ℝ} (hp : 0 < p) (w : ℝ) :
    𝓕 (inverseWatsonKernel ν p) w =
      BesselTransform.K ν (watsonLeftArgument p (-2 * Real.pi * w)) *
        BesselTransform.K ν (watsonRightArgument p (-2 * Real.pi * w)) := by
  rw [← integral_inverseWatsonKernel_phase ν hp]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * (w * s) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (((-2 * Real.pi * w) * s : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  exact mul_comm _ _

theorem inverseWatsonKernel_fourier_integrable (ν : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (𝓕 (inverseWatsonKernel ν p)) := by
  obtain ⟨h0, h1, h2⟩ := inverseWatson_jet_integrable ν hp
  exact integrable_fourier_of_two_jets h0 h1 h2 (hasDerivAt_inverseWatsonKernel ν hp)
    (hasDerivAt_inverseWatsonFirst ν hp)

/-- Absolute convergence of the physical product inverse, at every complex K order. -/
theorem integrable_inverseWatson_product (ν : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun d : ℝ => BesselTransform.K ν (watsonLeftArgument p d) *
      BesselTransform.K ν (watsonRightArgument p d)) := by
  have hc : (-2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hi := (inverseWatsonKernel_fourier_integrable ν hp).comp_mul_right' (inv_ne_zero hc)
  apply hi.congr
  apply Eventually.of_forall
  intro d
  dsimp only
  rw [inverseWatsonKernel_fourier ν hp,
    show -2 * Real.pi * (d * (-2 * Real.pi)⁻¹) = d by field_simp]

/-- The complete inverse Watson product formula, with the exact angular Fourier normalization.
It expresses the order-doubled DI kernel through genuine native radial products. -/
theorem inverse_watson_product (ν : ℂ) {p : ℝ} (hp : 0 < p) :
    (1 / (2 * Real.pi) : ℝ) • (∫ d : ℝ,
      BesselTransform.K ν (watsonLeftArgument p d) *
        BesselTransform.K ν (watsonRightArgument p d)) = BesselTransform.K (2 * ν) p := by
  have hi := (inverseWatson_jet_integrable ν hp).1.fourierInv_fourier_eq
    (inverseWatsonKernel_fourier_integrable ν hp) (hasDerivAt_inverseWatsonKernel ν hp 0).continuousAt
  have hzero : (∫ w : ℝ, 𝓕 (inverseWatsonKernel ν p) w) = BesselTransform.K (2 * ν) p := by
    simpa only [Real.fourierInv_eq', RCLike.inner_apply, zero_mul, mul_zero, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_smul, inverseWatsonKernel,
      inverseWatsonRoot, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_one, mul_one, Complex.ofReal_one, div_one] using hi
  have hchange := Measure.integral_comp_mul_left (fun d : ℝ =>
    BesselTransform.K ν (watsonLeftArgument p d) *
      BesselTransform.K ν (watsonRightArgument p d)) (-2 * Real.pi)
  have hc : |(-2 * Real.pi : ℝ)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_inv, abs_of_neg (by nlinarith [Real.pi_pos])]
    field_simp
  rw [hc] at hchange
  rw [← hchange, ← hzero]
  apply integral_congr_ae
  exact Eventually.of_forall (fun w => (inverseWatsonKernel_fourier ν hp w).symm)

end

end Erdos287.KuznetsovRadial
