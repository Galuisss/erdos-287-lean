import Erdos287.KuznetsovRadial.KOperator

noncomputable section

open Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual Hilbert-space K Wronskian of radial Cauchy data. -/
def operatorKWronskian (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a : ℝ)
    (V Vp : ℝ → H) (y : ℝ) : H :=
  physicalKOperator M hM a y (Vp y) - physicalKFirstOperator M hM a y (V y)

lemma operatorKWronskian_hasDerivAt_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) {V Vp : ℝ → H}
    (hV : HasDerivAt V (Vp y) y)
    (hVp : HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y) :
    HasDerivAt (operatorKWronskian M hM a V Vp) 0 y := by
  have hh := (hasDerivAt_complexOperator_apply (physicalKOperator_hasDerivAt M hM ha hy) hVp).sub
    (hasDerivAt_complexOperator_apply (physicalKFirstOperator_hasDerivAt M hM ha hy) hV)
  convert hh using 1
  · rfl
  · have hcomm := congrArg (fun S : H →L[ℂ] H => S (V y)) (physicalKOperator_commute M hM a y).eq
    change M (physicalKOperator M hM a y (V y)) = physicalKOperator M hM a y (M (V y)) at hcomm
    rw [physicalKOperator_equation M hM ha hy]
    simp only [sub_apply, smul_apply, mul_apply_eq_comp, map_sub,
      ContinuousLinearMap.map_smul_of_tower, hcomm]
    abel

lemma operatorKWronskian_constant (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y) :
    ∃ W : H, ∀ y, 0 < y → operatorKWronskian M hM a V Vp y = W := by
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :=
    operatorKWronskian_hasDerivAt_zero M hM ha hy (hV y hy) (hVp y hy)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

lemma operatorKWronskian_tendsto_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H} {D : ℝ} (_hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    Tendsto (operatorKWronskian M hM a V Vp) atTop (𝓝 0) := by
  have hbound : ∀ᶠ y : ℝ in atTop, ‖operatorKWronskian M hM a V Vp y‖ ≤
      D * (y * ‖physicalKOperator M hM a y‖ + y * ‖physicalKFirstOperator M hM a y‖) := by
    filter_upwards [hpoly] with y hy
    calc
      _ ≤ ‖physicalKOperator M hM a y (Vp y)‖ + ‖physicalKFirstOperator M hM a y (V y)‖ := norm_sub_le _ _
      _ ≤ ‖physicalKOperator M hM a y‖ * ‖Vp y‖ + ‖physicalKFirstOperator M hM a y‖ * ‖V y‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖physicalKOperator M hM a y‖ * (D * y) + ‖physicalKFirstOperator M hM a y‖ * (D * y) :=
        add_le_add (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hy.1 (norm_nonneg _))
      _ = _ := by ring
  have hm : Tendsto (fun y : ℝ => D * (y * ‖physicalKOperator M hM a y‖ +
      y * ‖physicalKFirstOperator M hM a y‖)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ((physicalKOperator_decay M hM ha).add (physicalKFirstOperator_decay M hM ha)).const_mul D
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hm

/-- Polynomially bounded actual Hilbert-space radial solutions have zero genuine K Wronskian.
This kills the growing radial branch on the full bounded spectral band at once. -/
theorem operatorKWronskian_eq_zero (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {V Vp : ℝ → H}
    (hV : ∀ y, 0 < y → HasDerivAt V (Vp y) y)
    (hVp : ∀ y, 0 < y → HasDerivAt Vp (a ^ 2 • V y - (1 / y ^ 2 : ℝ) • M (V y)) y)
    {D : ℝ} (hD : 0 ≤ D)
    (hpoly : ∀ᶠ y : ℝ in atTop, ‖V y‖ ≤ D * y ∧ ‖Vp y‖ ≤ D * y) :
    ∀ y, 0 < y → physicalKOperator M hM a y (Vp y) = physicalKFirstOperator M hM a y (V y) := by
  obtain ⟨W, hW⟩ := operatorKWronskian_constant M hM ha hV hVp
  have ht := operatorKWronskian_tendsto_zero M hM ha hD hpoly
  have he : operatorKWronskian M hM a V Vp =ᶠ[atTop] (fun _ => W) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hW y hy
  have hW0 : W = 0 := tendsto_nhds_unique tendsto_const_nhds (ht.congr' he)
  intro y hy
  have hh := hW y hy
  rw [hW0] at hh
  exact sub_eq_zero.mp hh

end Erdos287.KuznetsovRadial
