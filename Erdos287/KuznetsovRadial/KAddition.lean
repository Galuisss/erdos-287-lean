import Erdos287.KuznetsovRadial.KShiftIntegrability
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The actual imaginary-order K addition formula, through shifted Fourier pairing. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

private theorem integral_fourier_product {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (hFg : Integrable (𝓕 g)) (hgc : Continuous g) :
    (∫ w : ℝ, 𝓕 f w * 𝓕 g w) = ∫ u : ℝ, f u * g (-u) := by
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext u v
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar (by fun_prop) hf hFg
  rw [hflip] at h
  change (∫ w : ℝ, 𝓕 f w * 𝓕 g w) = ∫ u : ℝ, f u * 𝓕 (𝓕 g) u at h
  rw [h]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  have hinv := hg.fourierInv_fourier_eq hFg (hgc.continuousAt (x := -u))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hinv
  rw [hinv]

theorem integral_weightedImaginaryK_product {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ t : ℝ, weightedImaginaryK x θ t * weightedImaginaryK y θ t) =
      (Real.pi / 2 : ℂ) * ∫ u : ℝ, kShiftHeat x θ u * kShiftHeat y θ (-u) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hp := integral_fourier_product (kShiftHeat_integrable hx (Real.cos_pos_of_mem_Ioo hθ))
    (kShiftHeat_integrable hy (Real.cos_pos_of_mem_Ioo hθ)) (kShiftHeat_fourier_integrable hy hθ)
    (by unfold kShiftHeat; fun_prop)
  have hscale : (∫ t : ℝ, kShiftFourier x θ t * kShiftFourier y θ t) =
      (c : ℂ) * ∫ u : ℝ, kShiftHeat x θ u * kShiftHeat y θ (-u) := by
    have hs := congrArg (fun z : ℂ => c • z) (Measure.integral_comp_mul_left
      (fun t => kShiftFourier x θ t * kShiftFourier y θ t) c)
    rw [smul_smul, abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne', one_smul] at hs
    rw [← hs]
    simp_rw [show c = 2 * Real.pi from rfl, ← kShiftHeat_fourier]
    rw [hp, Complex.real_smul]
  have hleft : (∫ t : ℝ, kShiftFourier x θ t * kShiftFourier y θ t) =
      4 * ∫ t : ℝ, weightedImaginaryK x θ t * weightedImaginaryK y θ t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [kShiftFourier_eq_exp_K hx hθ, kShiftFourier_eq_exp_K hy hθ]
    unfold weightedImaginaryK
    rw [show -θ * t = -t * θ by ring]
    ring
  rw [hleft] at hscale
  dsimp only [c] at hscale
  push_cast at hscale
  linear_combination hscale / 4

/-- The native complex hyperbolic Laplace integral depends on the Euclidean length of its
real and imaginary coefficients. -/
theorem integral_hyperbolic_laplace {p q : ℝ} (hp : 0 < p) :
    (∫ u : ℝ, Complex.exp (-((p : ℂ) * (Real.cosh u : ℂ) +
      Complex.I * (q : ℂ) * (Real.sinh u : ℂ)))) =
        2 * BesselTransform.K 0 (Real.sqrt (p ^ 2 + q ^ 2)) := by
  let z : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  let r : ℝ := ‖z‖
  let θ : ℝ := Complex.arg z
  have hzre : z.re = p := by simp [z]
  have hzim : z.im = q := by simp [z]
  have hz : z ≠ 0 := by intro he; have h := congrArg Complex.re he; rw [hzre] at h; simpa using hp.ne' h
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    apply abs_lt.mp
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hzre]; exact hp))
  have hcos : r * Real.cos θ = p := by simpa only [r, θ, hzre] using Complex.norm_mul_cos_arg z
  have hsin : r * Real.sin θ = q := by simpa only [r, θ, hzim] using Complex.norm_mul_sin_arg z
  have heq : (fun u : ℝ => Complex.exp (-((p : ℂ) * (Real.cosh u : ℂ) +
      Complex.I * (q : ℂ) * (Real.sinh u : ℂ)))) = kShiftHeat r θ := by
    ext u
    rw [kShiftHeat, cosh_shift_explicit]
    congr 1
    have hc : (r : ℂ) * (Real.cos θ : ℂ) = (p : ℂ) := by exact_mod_cast hcos
    have hs : (r : ℂ) * (Real.sin θ : ℂ) = (q : ℂ) := by exact_mod_cast hsin
    simp only [Complex.ofReal_mul]
    linear_combination (Real.cosh u : ℂ) * hc + Complex.I * (Real.sinh u : ℂ) * hs
  rw [heq]
  have hi := kShiftFourier_eq_exp_K hr hθ 0
  simp only [neg_zero, mul_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero] at hi
  have hfun : kShiftFourierKernel r θ 0 = kShiftHeat r θ := by
    ext u
    simp only [kShiftFourierKernel, kShiftPhase, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one]
  rw [kShiftFourier, hfun] at hi
  simpa only [r, z, Complex.norm_add_mul_I] using hi

def kAdditionRadius (x y θ : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * θ))

lemma kAdditionRadius_square_form (x y θ : ℝ) :
    ((x + y) * Real.cos θ) ^ 2 + ((x - y) * Real.sin θ) ^ 2 =
      x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  linear_combination (x - y) ^ 2 * Real.sin_sq_add_cos_sq θ

theorem kAdditionRadius_pos {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < kAdditionRadius x y θ := by
  unfold kAdditionRadius
  rw [← kAdditionRadius_square_form]
  have hp : 0 < (x + y) * Real.cos θ := mul_pos (add_pos hx hy) (Real.cos_pos_of_mem_Ioo hθ)
  positivity

lemma kShiftHeat_product (x y θ u : ℝ) :
    kShiftHeat x θ u * kShiftHeat y θ (-u) =
      Complex.exp (-((((x + y) * Real.cos θ : ℝ) : ℂ) * (Real.cosh u : ℂ) +
        Complex.I * (((x - y) * Real.sin θ : ℝ) : ℂ) * (Real.sinh u : ℂ))) := by
  rw [kShiftHeat, kShiftHeat, ← Complex.exp_add, cosh_shift_explicit,
    cosh_shift_explicit, Real.cosh_neg, Real.sinh_neg]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
  ring

/-- The full absolutely convergent native K addition formula in the open strip. -/
theorem K_imaginary_order_addition {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ t : ℝ, weightedImaginaryK x θ t * weightedImaginaryK y θ t) =
      (Real.pi : ℂ) * BesselTransform.K 0 (kAdditionRadius x y θ) := by
  rw [integral_weightedImaginaryK_product hx hy hθ]
  simp_rw [kShiftHeat_product]
  rw [integral_hyperbolic_laplace (mul_pos (add_pos hx hy) (Real.cos_pos_of_mem_Ioo hθ)),
    kAdditionRadius_square_form]
  change (Real.pi / 2 : ℂ) * (2 * BesselTransform.K 0 (kAdditionRadius x y θ)) = _
  ring

end

end Erdos287.KuznetsovRadial
