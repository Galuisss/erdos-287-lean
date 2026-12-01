module

public import Erdos287.SpectralGap.StripMean

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem stripLp_inner_height {F : UpperHalfPlane → ℂ} {φ : ℝ → ℂ}
    {b : ℝ} (hb : 0 < b) (hF : MemLp F 2 (volume.restrict (highStrip b)))
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))) :
    inner ℂ (hF.toLp F) (hφ.toLp (fun z => φ z.im)) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient F 0 y)) := by
  have hI : IntegrableOn (fun z => φ z.im * conj (F z)) (highStrip b) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hφ.toLp (fun z => φ z.im))).congr
    filter_upwards [hF.coeFn_toLp, hφ.coeFn_toLp] with z hz hφz
    rw [RCLike.inner_apply, hz, hφz]
  rw [L2.inner_def]
  apply Eq.trans _ (integral_highStrip_height_pairing hb hI)
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hφ.coeFn_toLp] with z hz hφz
  rw [RCLike.inner_apply, hz, hφz]

lemma heightFourierCoefficient_stripMean (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (stripMean F) 0 y = heightFourierCoefficient F 0 y := by
  change (∫ x in (0 : ℝ)..1,
    stripMean F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-0) x) = _
  have he (x : ℝ) : stripMean F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) * phase (-0) x =
      heightFourierCoefficient F 0 y := by
    dsimp only [stripMean]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [neg_zero, phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rfl
  simp_rw [he]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]

/-- The actual height mean is the Hilbert component in the height-only directions. -/
theorem stripMean_inner_eq_self {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b))) :
    let hp := stripMean_memLp hF hper hb
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
    inner ℂ (hLp.toLp F) (hp.toLp (stripMean F)) =
      inner ℂ (hp.toLp (stripMean F)) (hp.toLp (stripMean F)) := by
  dsimp only
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  have hl := stripLp_inner_height (φ := heightFourierCoefficient F 0) hb hLp hp
  have hr := stripLp_inner_height (φ := heightFourierCoefficient F 0) hb hp hp
  refine hl.trans (Eq.trans ?_ hr.symm)
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  dsimp only
  rw [heightFourierCoefficient_stripMean F (hb.trans_le hy)]

/-- The constant-term defect of a smooth approximant is controlled by its actual strip `L²`
distance to any genuine constant-term-zero vector. -/
theorem stripMean_norm_le_dist_cusp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    {u : Lp ℂ 2 (volume.restrict (highStrip b))} (hu : u ∈ stripCuspSpace b) :
    let hp := stripMean_memLp hF hper hb
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
    ‖hp.toLp (stripMean F)‖ ≤ ‖hLp.toLp F - u‖ := by
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  let p := hp.toLp (stripMean F)
  have hgen : p ∈ Submodule.span ℂ (stripHeightGenerators b) := by
    apply Submodule.subset_span
    exact ⟨heightFourierCoefficient F 0,
      heightFourierCoefficient_measurable hF.continuous.measurable 0, hp, rfl⟩
  have hup : inner ℂ u p = 0 := (Submodule.mem_orthogonal' _ _).mp hu p hgen
  have hi : inner ℂ (hLp.toLp F - u) p = inner ℂ p p := by
    rw [inner_sub_left, hup, sub_zero]
    exact stripMean_inner_eq_self hF hper hb hLp
  have hn := norm_inner_le_norm (𝕜 := ℂ) (hLp.toLp F - u) p
  rw [hi, inner_self_eq_norm_sq_to_K] at hn
  change ‖((‖p‖ : ℂ) ^ 2)‖ ≤ _ at hn
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hn
  change ‖p‖ ≤ ‖hLp.toLp F - u‖
  nlinarith [norm_nonneg p, norm_nonneg (hLp.toLp F - u)]

end

end Erdos287.SpectralGap
