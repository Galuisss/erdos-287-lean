module

public import Erdos287.HolomorphicPoincare.GaussianConvergence
public import Erdos287.HolomorphicPoincare.Unfolding

/-! The actual Gaussian Fourier seed and absolute weight-two strip unfolding hypotheses. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm

def gaussianSeed (n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  seed n z * (Real.exp (-ε / z.im) : ℂ)

lemma gaussianSeed_continuous (n : ℕ) (ε : ℝ) : Continuous (gaussianSeed n ε) := by
  unfold gaussianSeed
  apply (seed_mdifferentiable n).continuous.mul
  exact Complex.continuous_ofReal.comp
    ((continuous_const.div continuous_im (fun z => z.im_ne_zero)).rexp)

lemma petersson_gaussianSeed (n : ℕ) (ε : ℝ) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    petersson 2 (gaussianSeed n ε) f z =
      (Real.exp (-ε / z.im) : ℂ) * petersson 2 (seed n) f z := by
  simp only [petersson, gaussianSeed, map_mul, Complex.conj_ofReal]
  ring

lemma gaussianTerm_eq_slash {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) :
    gaussianTerm n ε q = gaussianSeed n ε ∣[(2 : ℤ)] (representative q).val := by
  funext z
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  conv_lhs => rw [← he]
  simp only [gaussianTerm, term_mk, height_mk, gaussianSeed, ModularForm.SL_slash_apply]
  ring

lemma petersson_gaussianTerm_eq_comp {N : ℕ} (n : ℕ) (ε : ℝ) (f : Forms N 2)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    petersson 2 (gaussianTerm n ε q) f z =
      petersson 2 (gaussianSeed n ε) f (cuspRepresentative q • z) := by
  rw [gaussianTerm_eq_slash, cuspRepresentative_smul]
  have hf : (f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (representative q).val = f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨(representative q).val, (representative q).property, rfl⟩
  conv_lhs => arg 3; rw [← hf]
  exact petersson_slash_SL _ _ _ _ _

lemma gaussianSeed_translate (n : ℕ) (ε : ℝ) (m : ℤ) (z : UpperHalfPlane) :
    gaussianSeed n ε ((m : ℝ) +ᵥ z) = gaussianSeed n ε z := by
  simp only [gaussianSeed, seed_translate, vadd_im]

lemma petersson_gaussianSeed_invariant_infinity {N : ℕ} (n : ℕ) (ε : ℝ)
    (f : Forms N 2) (h : effectiveInfinity N) (z : UpperHalfPlane) :
    petersson 2 (gaussianSeed n ε) f (h • z) = petersson 2 (gaussianSeed n ε) f z := by
  obtain ⟨m, hm⟩ := effectiveInfinity_exists_translation h
  rw [hm]
  have hf : f ((m : ℝ) +ᵥ z) = f z := by
    apply SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    simp only [CongruenceSubgroup.strictPeriods_Gamma0, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by simp⟩
  simp only [petersson, gaussianSeed_translate, hf, vadd_im]

theorem integrableOn_petersson_gaussianSeed_standardStrip {N n : ℕ} [NeZero N]
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    IntegrableOn (petersson 2 (gaussianSeed n ε) f) standardStrip := by
  obtain ⟨C, hC, hf⟩ := norm_petersson_seed_bound (w := 1) n f
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hradial := (scaled_powerExp_integrable_Ioi 0
    (by positivity : (0 : ℝ) < 2 * Real.pi * n)).const_mul (C / ε)
  simp only [pow_zero, one_mul] at hradial
  have hmajorant : Integrable
      (fun p : ℝ × ℝ => (C / ε) * Real.exp (-(2 * Real.pi * n * p.2)))
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ico (0 : ℝ) 1))).mul_prod hradial
  apply integrableOn_standardStrip_of_coordinates
  apply hmajorant.mono'
  · have hcont := petersson_continuous 2 (gaussianSeed_continuous n ε)
      (ModularFormClass.continuous f)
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
    change ‖(1 / p.2 ^ 2 : ℝ) • petersson 2 (gaussianSeed n ε) f
      (ofComplex (⟨p.1, p.2⟩ : ℂ))‖ ≤ _
    rw [petersson_gaussianSeed, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / p.2 ^ 2), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), him]
    have hbase := hf (ofComplex (⟨p.1, p.2⟩ : ℂ))
    simp only [him, pow_one] at hbase
    have hh := mul_le_mul (exp_neg_div_le hε hy) hbase (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / p.2 ^ 2)).trans_eq
    field_simp

end

end Erdos287.HolomorphicPoincare
