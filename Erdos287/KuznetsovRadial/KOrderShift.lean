import Erdos287.KuznetsovRadial.KHeatShift

/-! A real-parameter proof of the genuine K order shift, from Cauchy–Riemann and L¹ integration. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma kShiftFourierKernel_tendsto_zero {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) (t : ℝ) :
    Tendsto (kShiftFourierKernel x θ t) atBot (𝓝 0) ∧
      Tendsto (kShiftFourierKernel x θ t) atTop (𝓝 0) := by
  have hp : 0 < x * Real.cos θ := mul_pos hx hθ
  have hcoshbot : Tendsto Real.cosh atBot atTop := by
    simpa only [Function.comp_def, Real.cosh_neg] using
      BesselTransform.tendsto_cosh_atTop_local.comp tendsto_neg_atBot_atTop
  have htop := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hp BesselTransform.tendsto_cosh_atTop_local)
  have hbot := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hp hcoshbot)
  simp only [Function.comp_def, neg_mul] at htop hbot
  have hn (u : ℝ) : ‖kShiftFourierKernel x θ t u‖ =
      Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
    rw [kShiftFourierKernel, norm_mul, norm_kShiftPhase, mul_one, norm_kShiftHeat]
  simp only [neg_mul] at hn
  exact ⟨squeeze_zero_norm' (Eventually.of_forall (fun u => (hn u).le)) hbot,
    squeeze_zero_norm' (Eventually.of_forall (fun u => (hn u).le)) htop⟩

lemma kShift_integral_first_u {x θ : ℝ} (hx : 0 < x) (hθ : 0 < Real.cos θ) (t : ℝ) :
    (∫ u : ℝ, kShiftFirstU x θ u * kShiftPhase t u) =
      (Complex.I * (t : ℂ)) * kShiftFourier x θ t := by
  obtain ⟨h0, h1, _⟩ := kShiftFourier_integrable hx hθ t
  obtain ⟨hbot, htop⟩ := kShiftFourierKernel_tendsto_zero hx hθ t
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_kShiftFourierKernel_u x θ t)
    (h1.sub (h0.const_mul (Complex.I * (t : ℂ)))) hbot htop
  rw [integral_sub h1 (h0.const_mul _), integral_const_mul, sub_self] at h
  exact sub_eq_zero.mp h

theorem hasDerivAt_kShiftFourier_theta {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 < Real.cos θ) (t : ℝ) :
    HasDerivAt (fun θ => kShiftFourier x θ t) (-(t : ℂ) * kShiftFourier x θ t) θ := by
  let c := Real.cos θ / 2
  have hc : 0 < c := half_pos hθ
  let S := {s : ℝ | c ≤ Real.cos s}
  have hS : S ∈ 𝓝 θ := by
    have h := Real.continuous_cos.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show c < Real.cos θ by dsimp [c]; linarith))
    filter_upwards [h] with s hs
    exact (show c < Real.cos s from hs).le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => kShiftFourierKernel x s t u)
    (F' := fun s u => kShiftFourierFirst x s t u) hS
    (Eventually.of_forall (fun _ => by unfold kShiftFourierKernel kShiftHeat kShiftPhase; fun_prop))
    (kShiftFourier_integrable hx hθ t).1
    (by unfold kShiftFourierFirst kShiftFirstU kShiftHeat kShiftPhase; fun_prop)
    (Eventually.of_forall (fun u s hs => (kShiftFourier_uniform_bounds hx hc hs t u).2.2))
    ((integrable_watsonEnvelope (show 0 < 2 * x * c by positivity)).const_mul x)
    (Eventually.of_forall (fun u s _ => hasDerivAt_kShiftFourierKernel_theta x s t u))).2
  apply hd.congr_deriv
  change (∫ u : ℝ, (Complex.I * kShiftFirstU x θ u) * kShiftPhase t u) = _
  simp_rw [mul_assoc]
  rw [integral_const_mul, kShift_integral_first_u hx hθ t]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma kShiftFourier_zero {x : ℝ} (hx : 0 < x) (t : ℝ) :
    kShiftFourier x 0 t = 2 * BesselTransform.K ((t : ℂ) * Complex.I) x := by
  have heq : kShiftFourierKernel x 0 t =
      BesselConnection.wholeIntegrand (-((t : ℂ) * Complex.I)) x := by
    ext u
    simp only [kShiftFourierKernel, kShiftHeat, kShiftPhase, Complex.ofReal_zero,
      zero_mul, add_zero, ← Complex.ofReal_cosh, BesselConnection.wholeIntegrand]
    have he : Complex.exp (-(x : ℂ) * (Real.cosh u : ℂ)) =
        (Real.exp (-x * Real.cosh u) : ℂ) := by push_cast; rfl
    rw [he]
    congr 1
    congr 1
    ring
  rw [kShiftFourier, heq, BesselConnection.integral_wholeIntegrand _ hx,
    BesselTransform.K_neg_order]

/-- Genuine exponential order shift in the open strip, obtained entirely by real differentiation. -/
theorem kShiftFourier_eq_exp_K {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (t : ℝ) :
    kShiftFourier x θ t = (Real.exp (-t * θ) : ℂ) *
      (2 * BesselTransform.K ((t : ℂ) * Complex.I) x) := by
  let F : ℝ → ℂ := fun s => (Real.exp (t * s) : ℂ) * kShiftFourier x s t
  have hderiv (s : ℝ) (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      HasDerivAt F 0 s := by
    have h := (((hasDerivAt_id s).const_mul t).exp.ofReal_comp).mul
      (hasDerivAt_kShiftFourier_theta hx (Real.cos_pos_of_mem_Ioo hs) t)
    convert! h using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_one, mul_one]
    ring
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hderiv s hs).deriv)
  have hzero : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have heq : (Real.exp (t * θ) : ℂ) * kShiftFourier x θ t =
      2 * BesselTransform.K ((t : ℂ) * Complex.I) x := by
    have h := (ha θ hθ).trans (ha 0 hzero).symm
    simpa only [F, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
      kShiftFourier_zero hx] using h
  have he : (Real.exp (t * θ) : ℂ) * (Real.exp (-t * θ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show t * θ + -t * θ = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (t * θ)).ne')
  rw [heq, ← mul_assoc, he, one_mul]

end

end Erdos287.KuznetsovRadial
