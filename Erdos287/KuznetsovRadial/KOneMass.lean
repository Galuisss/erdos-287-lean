import Erdos287.KuznetsovRadial.DIProfileCoordinates
import Erdos287.KuznetsovRadial.KOrderFourier

/-! The actual approximate-identity normalization `r K₁(r) → 1` for KL inversion. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kOneMass (r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))

lemma kOneMass_integrand_bound (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))‖ ≤ Real.exp (-s) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hsq := Real.sq_sqrt (show 0 ≤ r ^ 2 + s ^ 2 by positivity)
  have hnon := Real.sqrt_nonneg (r ^ 2 + s ^ 2)
  nlinarith [sq_nonneg r]

theorem kOneMass_integrable (r : ℝ) :
    IntegrableOn (fun s => Real.exp (-Real.sqrt (r ^ 2 + s ^ 2))) (Ioi (0 : ℝ)) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact kOneMass_integrand_bound r hs.le

theorem kOneMass_le_one (r : ℝ) : kOneMass r ≤ 1 := by
  rw [kOneMass, ← integral_exp_neg_Ioi_zero]
  apply integral_mono_ae (kOneMass_integrable r) (integrableOn_exp_neg_Ioi 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    kOneMass_integrand_bound r hs.le

theorem kOneMass_nonnegative (r : ℝ) : 0 ≤ kOneMass r :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem continuous_kOneMass : Continuous kOneMass := by
  apply continuous_of_dominated
    (bound := fun s : ℝ => Real.exp (-s))
  · intro r
    fun_prop
  · intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact kOneMass_integrand_bound r hs.le
  · exact integrableOn_exp_neg_Ioi 0
  · exact Eventually.of_forall (fun _ => by fun_prop)

theorem kOneMass_zero : kOneMass 0 = 1 := by
  rw [kOneMass, ← integral_exp_neg_Ioi_zero]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq hs.le]

/-- The positive K₁ normalization is an ordinary exponentially dominated integral. -/
theorem kOneMass_eq_mul_K_one {r : ℝ} (hr : 0 < r) :
    kOneMass r = r * SpectralKernel.K 1 r := by
  have him : (fun u : ℝ => r * Real.sinh u) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hr (Real.sinh_pos_iff.mpr hu)
    · intro hs
      refine ⟨Real.arsinh (s / r), Real.arsinh_pos_iff.mpr (div_pos hs hr), ?_⟩
      dsimp only
      rw [Real.sinh_arsinh]
      field_simp
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => ((Real.hasDerivAt_sinh u).const_mul r).hasDerivWithinAt)
    (fun u _ v _ huv => Real.sinh_injective (mul_left_cancel₀ hr.ne' huv))
    (fun s : ℝ => Real.exp (-Real.sqrt (r ^ 2 + s ^ 2)))
  rw [him] at h
  unfold kOneMass
  rw [h]
  have hsqrt (u : ℝ) : Real.sqrt (r ^ 2 + (r * Real.sinh u) ^ 2) = r * Real.cosh u := by
    rw [show r ^ 2 + (r * Real.sinh u) ^ 2 = (r * Real.cosh u) ^ 2 by
      nlinarith [congrArg (fun a : ℝ => r ^ 2 * a) (Real.cosh_sq_sub_sinh_sq u)],
      Real.sqrt_sq (mul_pos hr (Real.cosh_pos u)).le]
  simp_rw [hsqrt, abs_of_pos (mul_pos hr (Real.cosh_pos _))]
  rw [SpectralKernel.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  unfold SpectralKernel.integrand
  simp only [one_mul, smul_eq_mul]
  ring

theorem mul_K_one_le_one {r : ℝ} (hr : 0 < r) : r * SpectralKernel.K 1 r ≤ 1 := by
  rw [← kOneMass_eq_mul_K_one hr]
  exact kOneMass_le_one r

/-- The exact KL approximate-identity mass at the singular endpoint. -/
theorem tendsto_mul_K_one_at_zero :
    Tendsto (fun r : ℝ => r * SpectralKernel.K 1 r) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto kOneMass (𝓝[>] (0 : ℝ)) (𝓝 (kOneMass 0)) :=
    continuous_kOneMass.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [kOneMass_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact kOneMass_eq_mul_K_one hr

end

end Erdos287.KuznetsovRadial
