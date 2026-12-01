import Erdos287.KuznetsovRadial.WatsonBounds
import Erdos287.BesselTransform.KFrequencyBase
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-! Genuine Fourier resolution in the imaginary order of the native K kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

def kHeat (x u : ℝ) : ℂ := (Real.exp (-x * Real.cosh u) : ℂ)
def kHeatFirst (x u : ℝ) : ℂ := (-x * Real.sinh u : ℂ) * kHeat x u
def kHeatSecond (x u : ℝ) : ℂ :=
  ((x : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2 - (x : ℂ) * (Real.cosh u : ℂ)) * kHeat x u

lemma hasDerivAt_kHeat (x u : ℝ) : HasDerivAt (kHeat x) (kHeatFirst x u) u := by
  convert! (((Real.hasDerivAt_cosh u).const_mul (-x)).exp).ofReal_comp using 1
  simp only [kHeatFirst, kHeat, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

lemma hasDerivAt_kHeatFirst (x u : ℝ) :
    HasDerivAt (kHeatFirst x) (kHeatSecond x u) u := by
  convert! (((Real.hasDerivAt_sinh u).ofReal_comp.const_mul (-(x : ℂ))).mul
    (hasDerivAt_kHeat x u)) using 1
  simp only [kHeatSecond, kHeatFirst, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

lemma kHeat_contDiff (x : ℝ) : ContDiff ℝ ∞ (kHeat x) := by
  have hcosh : ContDiff ℝ ∞ Real.cosh := Real.contDiff_cosh
  have hreal : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-x * Real.cosh u)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp hreal

lemma kHeat_jet_bounds {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ‖kHeat x u‖ ≤ watsonEnvelope (2 * x) u ∧
    ‖kHeatFirst x u‖ ≤ x * watsonEnvelope (2 * x) u ∧
    ‖kHeatSecond x u‖ ≤ (x ^ 2 + x) * watsonEnvelope (2 * x) u := by
  have hC := Real.one_le_cosh u
  have hCp := (Real.cosh_pos u).le
  have hS : |Real.sinh u| ≤ Real.cosh u := by
    rw [abs_le]
    constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq u,
      sq_nonneg (Real.cosh u + Real.sinh u), sq_nonneg (Real.cosh u - Real.sinh u)]
  have hC2 : Real.cosh u ≤ Real.cosh u ^ 2 := by nlinarith
  have hCS2 : Real.sinh u ^ 2 ≤ Real.cosh u ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hnorm : ‖kHeat x u‖ = Real.exp (-x * Real.cosh u) := by
    simp only [kHeat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hE : watsonEnvelope (2 * x) u = Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) := by
    unfold watsonEnvelope
    congr 2
    ring
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
  · rw [kHeatFirst, norm_mul, hnorm]
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hS.trans hC2) hx.le)
      (Real.exp_pos (-x * Real.cosh u)).le
  · rw [kHeatSecond, norm_mul, hnorm]
    calc
      _ ≤ (x ^ 2 * |Real.sinh u| ^ 2 + x * Real.cosh u) * Real.exp (-x * Real.cosh u) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        convert! norm_sub_le ((x : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2)
          ((x : ℂ) * (Real.cosh u : ℂ)) using 1 <;>
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hx, abs_of_nonneg hCp]
      _ ≤ (x ^ 2 + x) * (Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u)) := by
        rw [sq_abs]
        nlinarith [mul_le_mul_of_nonneg_right hCS2
          (mul_nonneg (sq_nonneg x) (Real.exp_pos (-x * Real.cosh u)).le),
          mul_le_mul_of_nonneg_right hC2
          (mul_nonneg hx.le (Real.exp_pos (-x * Real.cosh u)).le)]

theorem kHeat_integrable_jet {x : ℝ} (hx : 0 < x) :
    Integrable (kHeat x) ∧ Integrable (kHeatFirst x) ∧ Integrable (kHeatSecond x) := by
  have hE := integrable_watsonEnvelope (mul_pos (by norm_num : (0 : ℝ) < 2) hx)
  refine ⟨hE.mono' (kHeat_contDiff x).continuous.aestronglyMeasurable
    (Eventually.of_forall (fun u => (kHeat_jet_bounds hx u).1)),
    (hE.const_mul x).mono' (by unfold kHeatFirst kHeat; fun_prop)
      (Eventually.of_forall (fun u => (kHeat_jet_bounds hx u).2.1)),
    (hE.const_mul (x ^ 2 + x)).mono' (by unfold kHeatSecond kHeat; fun_prop)
      (Eventually.of_forall (fun u => (kHeat_jet_bounds hx u).2.2))⟩

theorem kHeat_integrable_iteratedDeriv {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : j ≤ 2) :
    Integrable (iteratedDeriv j (kHeat x)) := by
  have hd : deriv (kHeat x) = kHeatFirst x := funext (fun u => (hasDerivAt_kHeat x u).deriv)
  have hd2 : deriv (kHeatFirst x) = kHeatSecond x :=
    funext (fun u => (hasDerivAt_kHeatFirst x u).deriv)
  interval_cases j <;> simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd, hd2]
  · exact (kHeat_integrable_jet hx).1
  · exact (kHeat_integrable_jet hx).2.1
  · exact (kHeat_integrable_jet hx).2.2

theorem kHeat_fourier_integrable {x : ℝ} (hx : 0 < x) : Integrable (𝓕 (kHeat x)) := by
  let C := (∫ u : ℝ, ‖kHeat x u‖) + (4 * Real.pi ^ 2)⁻¹ *
    ∫ u : ℝ, ‖iteratedDeriv 2 (kHeat x) u‖
  have hcontinuous : Continuous (𝓕 (kHeat x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (kHeat_integrable_jet hx).1
  apply (integrable_inv_one_add_sq.const_mul C).mono'
    hcontinuous.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  simpa only [mul_comm, C] using Real.one_add_sq_mul_norm_fourier_le
    ((kHeat_contDiff x).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    (kHeat_integrable_iteratedDeriv hx) t

/-- The imaginary-order native K function is exactly the angular Fourier transform of the
hyperbolic heat profile. -/
theorem kHeat_fourier {x : ℝ} (hx : 0 < x) (w : ℝ) :
    𝓕 (kHeat x) w = 2 * BesselTransform.K ((2 * Real.pi * w : ℂ) * Complex.I) x := by
  have heq : 𝓕 (kHeat x) w = ∫ u : ℝ,
      BesselConnection.wholeIntegrand (-((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) x u := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    simp only [BesselConnection.wholeIntegrand, kHeat, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]
    have he : (((-2 * Real.pi * (w * u) : ℝ) : ℂ) * Complex.I) =
        (-((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * (u : ℂ) := by push_cast; ring
    rw [he]
    exact mul_comm _ _
  rw [heq, BesselConnection.integral_wholeIntegrand _ hx,
    show -((2 * Real.pi * w : ℝ) : ℂ) * Complex.I =
      -((2 * Real.pi * w : ℂ) * Complex.I) by push_cast; ring,
    BesselTransform.K_neg_order]

/-- The standard angular Fourier inversion density, expressed through the genuine K integral. -/
def kOrderDensity (x t : ℝ) : ℂ := (1 / Real.pi : ℂ) * BesselTransform.K ((t : ℂ) * Complex.I) x

lemma kOrderDensity_eq_fourier {x : ℝ} (hx : 0 < x) (t : ℝ) :
    kOrderDensity x t = (1 / (2 * Real.pi) : ℝ) • 𝓕 (kHeat x) (t / (2 * Real.pi)) := by
  rw [kHeat_fourier hx,
    show 2 * (Real.pi : ℂ) * ((t / (2 * Real.pi) : ℝ) : ℂ) = (t : ℂ) by
      push_cast; field_simp]
  simp only [kOrderDensity, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem integrable_kOrderDensity {x : ℝ} (hx : 0 < x) : Integrable (kOrderDensity x) := by
  change Integrable (fun t => kOrderDensity x t)
  simp_rw [kOrderDensity_eq_fourier hx]
  have hi := ((kHeat_fourier_integrable hx).comp_mul_right' (by positivity :
    (2 * Real.pi : ℝ)⁻¹ ≠ 0)).smul (1 / (2 * Real.pi) : ℝ)
  apply hi.congr
  apply Eventually.of_forall
  intro t
  simp only [Pi.smul_apply, div_eq_mul_inv]

/-- Actual Fourier inversion in K's imaginary order, with the exact `dt/π` normalization. -/
theorem kOrderDensity_inverse {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (∫ t : ℝ, kOrderDensity x t * Complex.exp ((t : ℂ) * Complex.I * u)) = kHeat x u := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  let g : ℝ → ℂ := fun t => kOrderDensity x t * Complex.exp ((t : ℂ) * Complex.I * u)
  have hchange : (∫ t : ℝ, g t) = c • ∫ w : ℝ, g (c * w) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hinv := (kHeat_integrable_jet hx).1.fourierInv_fourier_eq (kHeat_fourier_integrable hx)
    (kHeat_contDiff x).continuous.continuousAt (v := u)
  calc
    _ = c • ∫ w : ℝ, g (c * w) := hchange
    _ = ∫ w : ℝ, Complex.exp (((c * (w * u) : ℝ) : ℂ) * Complex.I) * 𝓕 (kHeat x) w := by
      have heq (w : ℝ) : g (c * w) = (1 / c : ℝ) •
          (Complex.exp (((c * (w * u) : ℝ) : ℂ) * Complex.I) * 𝓕 (kHeat x) w) := by
        dsimp only [g]
        rw [kOrderDensity_eq_fourier hx]
        change ((1 / c : ℝ) • 𝓕 (kHeat x) (c * w / c)) *
          Complex.exp (((c * w : ℝ) : ℂ) * Complex.I * u) = _
        rw [mul_div_cancel_left₀ _ hc.ne']
        have he : Complex.exp (((c * w : ℝ) : ℂ) * Complex.I * u) =
            Complex.exp (((c * (w * u) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        rw [he, Complex.real_smul, Complex.real_smul]
        ring
      simp_rw [heq]
      rw [integral_smul, smul_smul, one_div, mul_inv_cancel₀ hc.ne', one_smul]
    _ = _ := by
      simpa only [Real.fourierInv_eq', RCLike.inner_apply, conj_trivial,
        smul_eq_mul, c, mul_comm, mul_left_comm, mul_assoc] using hinv

theorem K_imaginary_order_inverse {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (∫ t : ℝ, BesselTransform.K ((t : ℂ) * Complex.I) x *
      Complex.exp ((t : ℂ) * Complex.I * u)) =
        (Real.pi : ℂ) * (Real.exp (-x * Real.cosh u) : ℂ) := by
  have h := kOrderDensity_inverse hx u
  simp only [kOrderDensity, mul_assoc] at h
  rw [integral_const_mul] at h
  dsimp only [kHeat] at h
  have he := congrArg (fun z : ℂ => (Real.pi : ℂ) * z) h
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] at he
  simpa only [neg_mul, mul_comm, mul_left_comm, mul_assoc] using he

end

end Erdos287.KuznetsovRadial
