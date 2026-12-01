module

public import Erdos287.MaassPoincare.StripEnergyDensity.Coefficients
public import Erdos287.PoincareBound.Hilbert

@[expose] public section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter ContinuousMap
open scoped Topology ComplexConjugate

noncomputable section

/-- The actual finite Fourier projection of a continuous function on the width-one circle. -/
def circleProjection (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ n ∈ I, fourierCoeff f n • fourier n

lemma circleProjection_toLp (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f) =
      ∑ n ∈ I, fourierCoeff (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n • fourierLp 2 n := by
  simp only [circleProjection, map_sum, map_smul, fourierCoeff_toLp]

lemma circle_error_mass_eq_norm (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f -
        toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f)‖ ^ 2 := by
  rw [← map_sub, PoincareBound.l2_norm_sq_eq_integral]
  symm
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
    AddCircle.haarAddCircle (f - circleProjection I f)] with t ht
  rw [ht]
  rfl

lemma norm_sub_fourierProjection_sq_le (I : Finset ℤ)
    (x : Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance)) :
    ‖x - ∑ n ∈ I, fourierCoeff x n • fourierLp 2 n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let v : ℤ → Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance) := fourierLp 2
  have hv : Orthonormal ℂ v := orthonormal_fourier
  have hcoef (i : ℤ) : fourierCoeff x i = inner ℂ (v i) x := by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
    rw [coe_fourierBasis]
  simp_rw [hcoef]
  have h₂ : (∑ i ∈ I, ∑ j ∈ I, inner ℂ (v i) x * inner ℂ x (v j) * inner ℂ (v j) (v i)) =
      ∑ k ∈ I, inner ℂ (v k) x * inner ℂ x (v k) := hv.inner_left_right_finset
  have herror : ‖x - ∑ i ∈ I, inner ℂ (v i) x • v i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ I, ‖inner ℂ (v i) x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, sub_add]
    simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_sum, sum_inner]
    simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
      add_sub_cancel_right, sub_right_inj]
    simp only [map_sum, ← inner_conj_symm x]
    apply Finset.sum_congr rfl
    intro i hi
    rw [RCLike.inner_apply]
  change ‖x - ∑ i ∈ I, inner ℂ (v i) x • v i‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [herror]
  exact sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Exact Fourier projections contract the genuine circle error mass. -/
lemma circle_error_mass_le (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [circle_error_mass_eq_norm, circleProjection_toLp]
  apply (norm_sub_fourierProjection_sq_le I _).trans_eq
  rw [PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle f] with t ht
  rw [ht]

/-- Actual finite Fourier projection errors tend to zero in the true circle `L²` mass. -/
lemma circle_error_mass_tendsto (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun I : Finset ℤ =>
      ∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  have hs := hasSum_fourier_series_L2 (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  have hdiff := (tendsto_const_nhds (x := toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)).sub hs
  have hn := hdiff.norm.pow 2
  simpa only [circle_error_mass_eq_norm, circleProjection_toLp, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0)] using! hn

end

end Erdos287.MaassPoincare.StripEnergyDensity
