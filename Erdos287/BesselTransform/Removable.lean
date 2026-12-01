import Erdos287.BesselTransform.ComplexOrder

/-! The DI kernel at zero is the genuine removable value, rather than a division-by-zero value. -/

namespace Erdos287.BesselTransform

noncomputable section

open Filter
open scoped Topology

/-- The native small-argument DI kernel is continuous at its removable frequency zero. -/
theorem continuousAt_sameSignKernel_zero {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    ContinuousAt (fun t : ℂ ↦ sameSignKernel t x) 0 := by
  let F : ℂ → ℂ := fun z ↦ Complex.besselJ z x
  let D : ℂ := deriv F 0
  let N : ℂ → ℂ := fun t ↦ F (2 * Complex.I * t) - F (-2 * Complex.I * t)
  have hF : HasDerivAt F D 0 :=
    (hasDerivAt_native_besselJ_order hx hx' (z := 0) (by simp)).differentiableAt.hasDerivAt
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

end
end Erdos287.BesselTransform
