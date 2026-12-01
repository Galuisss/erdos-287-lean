import Erdos287.KuznetsovRadial.KAdditionKernel
import Erdos287.KuznetsovRadial.KOneMass

/-! Actual differentiation of the KL addition formula and its Abel kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma linear_mul_exp_neg_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r * Real.exp (-a * r) ≤ 1 / a := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * r))
    (Real.exp_pos (-a * r)).le
  have he : Real.exp (a * r) * Real.exp (-a * r) = 1 := by
    rw [← Real.exp_add, show a * r + -a * r = 0 by ring, Real.exp_zero]
  rw [he] at hh
  apply (le_div_iff₀ ha).mpr
  nlinarith [Real.exp_pos (-a * r)]

def kAdditionDerivativeIntegrand (x y θ t : ℝ) : ℂ :=
  (-2 * (t : ℂ)) * (weightedImaginaryK x θ t * weightedImaginaryK y θ t)

theorem hasDerivAt_kAdditionIntegrand (x y θ t : ℝ) :
    HasDerivAt (fun θ => weightedImaginaryK x θ t * weightedImaginaryK y θ t)
      (kAdditionDerivativeIntegrand x y θ t) θ := by
  have he := (((hasDerivAt_id θ).mul_const (-t)).exp).ofReal_comp
  have hx := he.mul_const (BesselTransform.K ((t : ℂ) * Complex.I) x)
  have hy := he.mul_const (BesselTransform.K ((t : ℂ) * Complex.I) y)
  convert! hx.mul hy using 1
  · ext s
    simp only [weightedImaginaryK, id_eq, mul_neg, neg_mul, Pi.mul_apply]
  · simp only [kAdditionDerivativeIntegrand, weightedImaginaryK, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one, one_mul, id_eq, mul_neg, neg_mul]
    ring

lemma kAdditionDerivative_uniform_bound {x y θ α δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hδ : 0 ≤ δ) (hδpi : δ < Real.pi / 2) (hθα : |θ| ≤ α) (hαδ : α < δ) (t : ℝ) :
    ‖kAdditionDerivativeIntegrand x y θ t‖ ≤
      (2 * (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) /
        (δ - α)) * Real.exp (-(δ - α) * |t|) := by
  let C := SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)
  have hC : 0 ≤ C := mul_nonneg (BesselTransform.realK_nonneg _ _) (BesselTransform.realK_nonneg _ _)
  have hgap : 0 < δ - α := sub_pos.mpr hαδ
  rw [kAdditionDerivativeIntegrand, norm_mul]
  have hnorm : ‖(-2 : ℂ) * (t : ℂ)‖ = 2 * |t| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hnorm]
  calc
    _ ≤ (2 * |t|) * (C * Real.exp (-(2 * (δ - α)) * |t|)) :=
      mul_le_mul_of_nonneg_left (norm_weightedImaginaryK_product_le hx hy hδ hδpi hθα hαδ t)
        (by positivity)
    _ = (2 * C) * (|t| * Real.exp (-(δ - α) * |t|)) * Real.exp (-(δ - α) * |t|) := by
      rw [show -(2 * (δ - α)) * |t| = -(δ - α) * |t| + -(δ - α) * |t| by ring,
        Real.exp_add]
      ring
    _ ≤ (2 * C) * (1 / (δ - α)) * Real.exp (-(δ - α) * |t|) := by
      gcongr
      exact linear_mul_exp_neg_le hgap (abs_nonneg t)
    _ = _ := by unfold C; ring

theorem kAdditionDerivative_local_bound {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ (S : Set ℝ) (bound : ℝ → ℝ), S ∈ 𝓝 θ ∧ Integrable bound ∧
      ∀ s ∈ S, ∀ t : ℝ, ‖kAdditionDerivativeIntegrand x y s t‖ ≤ bound t := by
  let α := (|θ| + Real.pi / 2) / 2
  let δ := (α + Real.pi / 2) / 2
  have habs : |θ| < Real.pi / 2 := abs_lt.mpr hθ
  have hθα : |θ| < α := by unfold α; linarith
  have hαpi : α < Real.pi / 2 := by unfold α; linarith
  have hαδ : α < δ := by unfold δ; linarith
  have hδpi : δ < Real.pi / 2 := by unfold δ; linarith
  have hδ : 0 ≤ δ := (abs_nonneg θ).trans (hθα.trans hαδ).le
  let S := {s : ℝ | |s| ≤ α}
  have hS : S ∈ 𝓝 θ := by
    have h := continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθα)
    filter_upwards [h] with s hs
    exact (show |s| < α from hs).le
  refine ⟨S, fun t : ℝ =>
      (2 * (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (y * Real.cos δ)) /
        (δ - α)) * Real.exp (-(δ - α) * |t|), hS,
      (integrable_exp_neg_abs (sub_pos.mpr hαδ)).const_mul _, ?_⟩
  intro s hs t
  exact kAdditionDerivative_uniform_bound hx hy hδ hδpi hs hαδ t

theorem kAdditionDerivative_integrable {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Integrable (kAdditionDerivativeIntegrand x y θ) := by
  obtain ⟨S, bound, hS, hi, hb⟩ := kAdditionDerivative_local_bound hx hy hθ
  have horderX := (BesselConnection.differentiable_K_order hx).continuous
  have horderY := (BesselConnection.differentiable_K_order hy).continuous
  apply hi.mono' (by unfold kAdditionDerivativeIntegrand weightedImaginaryK; fun_prop)
  exact Eventually.of_forall (hb θ (mem_of_mem_nhds hS))

theorem hasDerivAt_integral_kAddition {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun s : ℝ => ∫ t : ℝ, weightedImaginaryK x s t * weightedImaginaryK y s t)
      (∫ t : ℝ, kAdditionDerivativeIntegrand x y θ t) θ := by
  obtain ⟨S, bound, hS, hi, hb⟩ := kAdditionDerivative_local_bound hx hy hθ
  have horderX := (BesselConnection.differentiable_K_order hx).continuous
  have horderY := (BesselConnection.differentiable_K_order hy).continuous
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => weightedImaginaryK x s t * weightedImaginaryK y s t)
    (F' := fun s t => kAdditionDerivativeIntegrand x y s t) hS
    (Eventually.of_forall (fun _ => by unfold weightedImaginaryK; fun_prop))
    (weightedImaginaryK_product_integrable hx hy hθ)
    (by unfold kAdditionDerivativeIntegrand weightedImaginaryK; fun_prop)
    (Eventually.of_forall (fun t s hs => hb s hs t)) hi
    (Eventually.of_forall (fun t s _ => hasDerivAt_kAdditionIntegrand x y s t))).2

lemma firstDerivative_K_zero {r : ℝ} (hr : 0 < r) :
    BesselConnection.firstDerivative 0 r = -(SpectralKernel.K 1 r : ℂ) := by
  rw [← BesselTransform.K_ofReal 1 r]
  unfold BesselConnection.firstDerivative BesselTransform.K
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ici
  intro u _
  simp only [BesselConnection.firstIntegrand, BesselTransform.kIntegrand, zero_mul,
    Complex.cosh_zero, mul_one, Complex.ofReal_one, one_mul, ← Complex.ofReal_cosh]
  ring

lemma hasDerivAt_kAdditionRadius {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (kAdditionRadius x y)
      (-2 * x * y * Real.sin (2 * θ) / kAdditionRadius x y θ) θ := by
  have hr := kAdditionRadius_pos hx hy hθ
  have hD : 0 < x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * θ) := Real.sqrt_pos.mp hr
  have harg : HasDerivAt (fun s : ℝ => x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (2 * s))
      (-4 * x * y * Real.sin (2 * θ)) θ := by
    convert! ((((Real.hasDerivAt_cos (2 * θ)).comp θ
      ((hasDerivAt_id θ).const_mul 2)).const_mul (2 * x * y)).const_add (x ^ 2 + y ^ 2)) using 1
    ring
  convert! (Real.hasDerivAt_sqrt hD.ne').comp θ harg using 1
  dsimp only [kAdditionRadius]
  field_simp
  ring

/-- The derivative of the actual addition formula is the concrete K₁ Abel kernel. -/
theorem integral_kAdditionDerivative {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ t : ℝ, kAdditionDerivativeIntegrand x y θ t) =
      ((2 * Real.pi * x * y * Real.sin (2 * θ) / kAdditionRadius x y θ ^ 2) *
        kOneMass (kAdditionRadius x y θ) : ℝ) := by
  have hr := kAdditionRadius_pos hx hy hθ
  have hK := (BesselConnection.hasDerivAt_K 0 hr).scomp θ (hasDerivAt_kAdditionRadius hx hy hθ)
  rw [firstDerivative_K_zero hr] at hK
  have hright := hK.const_mul (Real.pi : ℂ)
  have heq : (fun s : ℝ => (Real.pi : ℂ) * BesselTransform.K 0 (kAdditionRadius x y s)) =ᶠ[𝓝 θ]
      (fun s : ℝ => ∫ t : ℝ, weightedImaginaryK x s t * weightedImaginaryK y s t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
    exact (K_imaginary_order_addition hx hy hs).symm
  have hd := (hasDerivAt_integral_kAddition hx hy hθ).unique
    (hright.congr_of_eventuallyEq heq.symm)
  rw [hd, kOneMass_eq_mul_K_one hr]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_neg]
  have hrc : (kAdditionRadius x y θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

end

end Erdos287.KuznetsovRadial
