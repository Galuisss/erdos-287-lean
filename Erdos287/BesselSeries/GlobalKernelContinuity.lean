import Erdos287.BesselSeries.GlobalKernelBound

namespace Erdos287.BesselTransform
noncomputable section
open Filter
open scoped Topology

theorem continuousAt_sameSignKernel_zero_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℂ ↦ sameSignKernel t x) 0 := by
  let F : ℂ → ℂ := fun z ↦ Complex.besselJ z x
  let D : ℂ := deriv F 0
  let N : ℂ → ℂ := fun t ↦ F (2 * Complex.I * t) - F (-2 * Complex.I * t)
  have hF : HasDerivAt F D 0 :=
    (KuznetsovRadial.differentiable_nativeJ_order_pos hx 0).hasDerivAt
  have hp : HasDerivAt (fun t : ℂ ↦ F (2 * Complex.I * t)) (D * (2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)) (by simp) using 1
    simp
  have hm : HasDerivAt (fun t : ℂ ↦ F (-2 * Complex.I * t)) (D * (-2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (-2 * Complex.I)) (by simp) using 1
    simp
  have hN : HasDerivAt N (4 * Complex.I * D) 0 := by
    convert! hp.sub hm using 1
    ring
  have hS : HasDerivAt (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t)) (Real.pi : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csinh
  have hn : Tendsto (fun t : ℂ ↦ N t / t) (𝓝[≠] 0) (𝓝 (4 * Complex.I * D)) := by
    simpa [slope_fun_def_field, N] using hN.tendsto_slope
  have hs : Tendsto (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t) / t) (𝓝[≠] 0)
      (𝓝 (Real.pi : ℂ)) := by
    simpa [slope_fun_def_field] using hS.tendsto_slope
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlim := (tendsto_const_nhds (x := (Real.pi : ℂ) / (2 * Complex.I))).mul (hn.div hs hπ)
  have hval : (Real.pi : ℂ) / (2 * Complex.I) * ((4 * Complex.I * D) / (Real.pi : ℂ)) = 2 * D := by
    field_simp
    ring
  rw [hval] at hlim
  rw [continuousAt_iff_punctured_nhds]
  have hzero : sameSignKernel 0 x = 2 * D := by simp [sameSignKernel, D, F]
  rw [hzero]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [sameSignKernel, ite_eq_right ht0]
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ht0]
  dsimp [N, F]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


theorem continuousAt_sameSignKernel_nonzero_pos {x : ℝ} (hx : 0 < x) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ sameSignKernel w x) t := by
  have hpos := (KuznetsovRadial.differentiable_nativeJ_order_pos hx
    (2 * Complex.I * t)).continuousAt.comp
    (f := fun w : ℂ ↦ 2 * Complex.I * w) (x := t) (by fun_prop)
  have hneg := (KuznetsovRadial.differentiable_nativeJ_order_pos hx
    (-2 * Complex.I * t)).continuousAt.comp
    (f := fun w : ℂ ↦ -2 * Complex.I * w) (x := t) (by fun_prop)
  have hc := (continuousAt_const.div (f := fun _ : ℂ ↦ (Real.pi : ℂ))
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * w)) t) hs).mul
      ((hpos.sub hneg).div_const (2 * Complex.I))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with w hw
  simp only [sameSignKernel, ite_eq_right hw, Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]

theorem continuous_sameSignKernel_real_pos {x : ℝ} (hx : 0 < x) :
    Continuous (fun t : ℝ ↦ sameSignKernel (t : ℂ) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    exact (continuousAt_sameSignKernel_zero_pos hx).comp
      (f := fun s : ℝ ↦ (s : ℂ)) (x := 0) Complex.continuous_ofReal.continuousAt
  · have hs : Complex.sinh ((Real.pi : ℂ) * (t : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero ht))
    exact (continuousAt_sameSignKernel_nonzero_pos hx (Complex.ofReal_ne_zero.mpr ht) hs).comp
      (f := fun s : ℝ ↦ (s : ℂ)) (x := t) Complex.continuous_ofReal.continuousAt

end
end Erdos287.BesselTransform
