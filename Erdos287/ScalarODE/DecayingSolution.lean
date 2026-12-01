module

public import Erdos287.ScalarODE
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Erdos287.ScalarODE

open Set Filter
open scoped Topology

noncomputable section

/-- The actual Wronskian of two complex scalar second-order solutions. -/
def solutionWronskian (c cp k kp : ℝ → ℂ) (y : ℝ) : ℂ := c y * kp y - cp y * k y

lemma solutionWronskian_hasDerivAt {V c cp k kp : ℝ → ℂ} {y : ℝ}
    (hc : HasDerivAt c (cp y) y) (hcp : HasDerivAt cp (V y * c y) y)
    (hk : HasDerivAt k (kp y) y) (hkp : HasDerivAt kp (V y * k y) y) :
    HasDerivAt (solutionWronskian c cp k kp) 0 y := by
  convert! (hc.mul hkp).sub (hcp.mul hk) using 1
  ring

lemma solutionWronskian_constant {V c cp k kp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp (V y * c y) y)
    (hk : ∀ y, 0 < y → HasDerivAt k (kp y) y)
    (hkp : ∀ y, 0 < y → HasDerivAt kp (V y * k y) y) :
    ∃ W : ℂ, ∀ y, 0 < y → solutionWronskian c cp k kp y = W := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :=
    solutionWronskian_hasDerivAt (hc y hy) (hcp y hy) (hk y hy) (hkp y hy)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

lemma solutionWronskian_tendsto_zero {c cp k kp : ℝ → ℂ} {C : ℝ}
    (_hC : 0 ≤ C) (hpoly : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖cp y‖ ≤ C * y)
    (hk : Tendsto (fun y : ℝ => y * ‖k y‖) atTop (𝓝 0))
    (hkp : Tendsto (fun y : ℝ => y * ‖kp y‖) atTop (𝓝 0)) :
    Tendsto (solutionWronskian c cp k kp) atTop (𝓝 0) := by
  have hbound : ∀ᶠ y : ℝ in atTop, ‖solutionWronskian c cp k kp y‖ ≤
      C * (y * ‖kp y‖ + y * ‖k y‖) := by
    filter_upwards [hpoly] with y hy
    calc
      _ ≤ ‖c y * kp y‖ + ‖cp y * k y‖ := norm_sub_le _ _
      _ = ‖c y‖ * ‖kp y‖ + ‖cp y‖ * ‖k y‖ := by rw [norm_mul, norm_mul]
      _ ≤ (C * y) * ‖kp y‖ + (C * y) * ‖k y‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hy.1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _))
      _ = _ := by ring
  have hright : Tendsto (fun y : ℝ => C * (y * ‖kp y‖ + y * ‖k y‖)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hkp.add hk).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound hright

/-- A polynomially bounded solution is a scalar multiple of any nontrivial decaying solution of the
same actual continuous-coefficient complex ODE. Zeros of the decaying solution are allowed. -/
theorem eq_mul_of_linear_growth_of_decaying_solution {V c cp k kp : ℝ → ℂ}
    (hV : ContinuousOn V (Ioi (0 : ℝ)))
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp (V y * c y) y)
    (hk : ∀ y, 0 < y → HasDerivAt k (kp y) y)
    (hkp : ∀ y, 0 < y → HasDerivAt kp (V y * k y) y)
    {C : ℝ} (hC : 0 ≤ C)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖c y‖ ≤ C * y ∧ ‖cp y‖ ≤ C * y)
    (hkdec : Tendsto (fun y : ℝ => y * ‖k y‖) atTop (𝓝 0))
    (hkpdec : Tendsto (fun y : ℝ => y * ‖kp y‖) atTop (𝓝 0))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hnonzero : k y₀ ≠ 0 ∨ kp y₀ ≠ 0) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * k y ∧ cp y = ρ * kp y := by
  obtain ⟨W, hW⟩ := solutionWronskian_constant hc hcp hk hkp
  have hdec := solutionWronskian_tendsto_zero hC hpoly hkdec hkpdec
  have hevent : solutionWronskian c cp k kp =ᶠ[atTop] (fun _ => W) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hW y hy
  have htW : Tendsto (fun _ : ℝ => W) atTop (𝓝 0) := hdec.congr' hevent
  have hW0 : W = 0 := tendsto_nhds_unique tendsto_const_nhds htW
  have hwr : c y₀ * kp y₀ - cp y₀ * k y₀ = 0 := by
    simpa only [solutionWronskian, hW0] using hW y₀ hy₀
  have hdata : ∃ ρ : ℂ, c y₀ = ρ * k y₀ ∧ cp y₀ = ρ * kp y₀ := by
    rcases hnonzero with hk0 | hkp0
    · refine ⟨c y₀ / k y₀, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hk0]
      · field_simp
        linear_combination -hwr
    · refine ⟨cp y₀ / kp y₀, ?_, ?_⟩
      · field_simp
        linear_combination hwr
      · rw [div_mul_cancel₀ _ hkp0]
  obtain ⟨ρ, hc0, hcp0⟩ := hdata
  have hscaled (y : ℝ) (hy : 0 < y) : HasDerivAt (fun t => ρ * kp t) (V y * (ρ * k y)) y := by
    convert! (hkp y hy).const_mul ρ using 1
    ring
  exact ⟨ρ, eq_of_initial_data hV hc hcp (fun y hy => (hk y hy).const_mul ρ) hscaled hy₀ hc0 hcp0⟩

end

end Erdos287.ScalarODE
