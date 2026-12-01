module

public import Erdos287.HolomorphicPoincare.CuspForm
public import Erdos287.HolomorphicSieve.GammaTail
public import Erdos287.MaassPoincare.CoordinateIntegration
public import Erdos287.MaassPoincare.LiftCoordinates

/-! Absolute integrability of the genuine holomorphic unfolding seed against every native cusp form. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups

lemma norm_weighted_even (w : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted (2 * w) f z‖ = z.im ^ w * ‖f z‖ := by
  have he : ((2 * w : ℕ) : ℝ) / 2 = w := by push_cast; ring
  simp only [weighted, he, Real.rpow_natCast, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg z.im_pos.le _)]

lemma weighted_bounded {N k : ℕ} [NeZero N] (f : Forms N k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖weighted k f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left (k : ℤ)
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
  refine ⟨|C| + 1, by positivity, fun z => ?_⟩
  have hh := hC z
  rw [← weighted_inner, inner_self_eq_norm_sq_to_K] at hh
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hh
  have hnorm := norm_nonneg (weighted k f z)
  have hab := le_abs_self C
  nlinarith [abs_nonneg C]

lemma norm_petersson_seed_bound {N w : ℕ} [NeZero N] (n : ℕ) (f : Forms N (2 * w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z,
      ‖petersson (2 * w : ℕ) (seed n) f z‖ ≤
        C * (z.im ^ w * Real.exp (-(2 * Real.pi * n * z.im))) := by
  obtain ⟨C, hC, hf⟩ := weighted_bounded f
  refine ⟨C, hC, fun z => ?_⟩
  rw [← weighted_inner]
  have hh := (norm_inner_le_norm (𝕜 := ℂ) (weighted (2 * w) (seed n) z)
    (weighted (2 * w) f z)).trans
      (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))
  rw [norm_weighted_even, norm_seed] at hh
  convert hh using 1 <;> ring

lemma scaled_powerExp_integrable_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun y : ℝ => powerExp m (a * y)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (powerExp m) 0 ha).mpr
      (by simpa using powerExp_integrable m)
  change Integrable (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (volume.restrict (Ioi (0 : ℝ)))
  convert hi.const_mul (a ^ m)⁻¹ using 1
  funext y
  simp only [powerExp, mul_pow]
  field_simp

lemma integrableOn_standardStrip_of_coordinates {f : UpperHalfPlane → ℂ}
    (hf : Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    IntegrableOn f standardStrip := by
  rw [integrableOn_hyperbolic_iff_complex f standardStrip measurableSet_standardStrip,
    coe_standardStrip]
  have hh : IntegrableOn (coordinateAreaIntegrand f) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hf
  have hc := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hh
  simpa only [coordinateAreaIntegrand, Function.comp_def,
    MeasurableEquiv.symm_apply_apply] using hc

/-- Absolute integrability on the complete cusp strip, including its small-height endpoint. -/
theorem integrableOn_petersson_seed_standardStrip {N w n : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    IntegrableOn (petersson (2 * w : ℕ) (seed n) f) standardStrip := by
  obtain ⟨C, hC, hf⟩ := norm_petersson_seed_bound n f
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hradial := (scaled_powerExp_integrable_Ioi (w - 2)
    (by positivity : (0 : ℝ) < 2 * Real.pi * n)).const_mul C
  have hmajorant : Integrable
      (fun p : ℝ × ℝ => C * (p.2 ^ (w - 2) * Real.exp (-(2 * Real.pi * n * p.2))))
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ico (0 : ℝ) 1))).mul_prod hradial
  apply integrableOn_standardStrip_of_coordinates
  apply hmajorant.mono'
  · have hcont := petersson_continuous ((2 * w : ℕ) : ℤ)
      (seed_mdifferentiable n).continuous (ModularFormClass.continuous f)
    unfold coordinateAreaIntegrand complexAreaIntegrand
    exact ((measurable_const.div (measurable_snd.pow_const 2)).smul
      (hcont.measurable.comp (measurable_ofComplex_chart.comp
        Complex.measurableEquivRealProd.symm.measurable))).aestronglyMeasurable
  · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ico (0 : ℝ) 1)).prod
        (volume.restrict (Ioi (0 : ℝ)))), p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)
    filter_upwards [hae] with p hp
    have hy : 0 < p.2 := hp.2
    have him : (ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
      rw [ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
      rfl
    change ‖(1 / p.2 ^ 2 : ℝ) • petersson (2 * w : ℕ) (seed n) f
      (ofComplex (⟨p.1, p.2⟩ : ℂ))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / p.2 ^ 2)]
    have hb := mul_le_mul_of_nonneg_left (hf (ofComplex (⟨p.1, p.2⟩ : ℂ)))
      (by positivity : 0 ≤ 1 / p.2 ^ 2)
    rw [him] at hb
    convert hb using 1
    have he : p.2 ^ w = p.2 ^ (w - 2) * p.2 ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hw]
    rw [he]
    field_simp

end

end Erdos287.HolomorphicPoincare
