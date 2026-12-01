module

public import Erdos287.MaassPoincare.LiftFourierL2

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

/-- Every actual quotient `L²` vector has square-integrable weighted horocycle Fourier tails.
This is the precise cusp integrability needed to select the decaying scalar ODE branch. -/
lemma surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ := H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2)
  let c := heightFourierCoefficient (surfaceL2Lift u) n
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2)) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact surfaceL2Lift_integrable_sq_highStrip hN u hb
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have heval (x y : ℝ) (hy : 0 < y) :
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then (1 / y ^ 2 : ℝ) * ‖coordinateL2Lift u (x, y)‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    change (1 / y ^ 2 : ℝ) • (f (UpperHalfPlane.ofComplex ⟨x, y⟩) : ℂ) = _
    change (1 / y ^ 2 : ℝ) •
      ((if b ≤ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im then
        ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) = _
    rw [him]
    split_ifs <;> simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero, coordinateL2Lift]
  let g : ℝ → ℝ := fun y => if b ≤ y then
    (1 / y ^ 2 : ℝ) * ∫ x in Ico (0 : ℝ) 1, ‖coordinateL2Lift u (x, y)‖ ^ 2 else 0
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x y hy), integral_complex_ofReal]
    dsimp only [g]
    split_ifs
    · rw [← integral_const_mul]
    · simp only [integral_zero, Complex.ofReal_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  let w : ℝ → ℝ := fun y => (1 / y ^ 2 : ℝ) * ‖c y‖ ^ 2
  let q := (Ici b).indicator w
  have hw : Measurable w := by
    exact (measurable_const.div (measurable_id.pow_const 2)).mul ((surfaceL2Lift_fourier_measurable u n).norm.pow_const 2)
  have hdom : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ‖q y‖ ≤ g y := by
    filter_upwards [hcoord.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y hy hypos
    have hy0 : y ≠ 0 := ne_of_gt hypos
    have hqnonneg : 0 ≤ q y := by
      change 0 ≤ (if b ≤ y then (1 / y ^ 2 : ℝ) * ‖c y‖ ^ 2 else 0)
      split_ifs <;> positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hqnonneg]
    by_cases hby : b ≤ y
    · have hslice : Integrable (fun x : ℝ => (1 / y ^ 2 : ℝ) * ‖coordinateL2Lift u (x, y)‖ ^ 2)
          (volume.restrict (Ico (0 : ℝ) 1)) := by
        have hr := hy.re
        apply hr.congr
        filter_upwards [] with x
        rw [RCLike.re_to_complex, heval x y hypos]
        simp only [hby, ↓reduceIte, Complex.ofReal_re]
      have hsq : Integrable (fun x : ℝ => ‖coordinateL2Lift u (x, y)‖ ^ 2)
          (volume.restrict (Ico (0 : ℝ) 1)) := by
        convert hslice.const_mul (y ^ 2) using 1
        funext x
        field_simp
      have hmem : MemLp (fun x : ℝ => surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨x, y⟩))
          2 (volume.restrict (Ico (0 : ℝ) 1)) := by
        apply (memLp_two_iff_integrable_sq_norm ?_).mpr hsq
        exact ((coordinateL2Lift_measurable u).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      change (Ici b).indicator w y ≤ g y
      rw [Set.indicator_of_mem (show y ∈ Ici b from hby)]
      dsimp only [w, g]
      simp only [hby, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (norm_heightFourierCoefficient_sq_le (surfaceL2Lift u) n y hmem) (by positivity)
    · change (Ici b).indicator w y ≤ g y
      rw [Set.indicator_of_notMem (show y ∉ Ici b from hby)]
      dsimp only [g]
      simp only [hby, ↓reduceIte]
      exact le_rfl
  have hq : IntegrableOn q (Ioi (0 : ℝ)) :=
    hg.mono' (hw.indicator measurableSet_Ici).aestronglyMeasurable hdom
  have htail : IntegrableOn w (Ici b) := by
    change Integrable ((Ici b).indicator w) (volume.restrict (Ioi (0 : ℝ))) at hq
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (show Ici b ⊆ Ioi (0 : ℝ) from fun y hy => hb.trans_le hy)] at hq
    exact hq
  have heq : (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) = w := by
    funext y
    change ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2 =
      (1 / y ^ 2 : ℝ) * ‖heightFourierCoefficient (surfaceL2Lift u) n y‖ ^ 2
    have hn := norm_div (heightFourierCoefficient (surfaceL2Lift u) n y) (y : ℂ)
    have hn' : ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ =
        ‖heightFourierCoefficient (surfaceL2Lift u) n y‖ / |y| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using! hn
    rw [hn', div_pow, sq_abs]
    ring
  rw [heq]
  refine ⟨htail, ?_⟩
  have hqi : (∫ y in Ioi (0 : ℝ), q y) = ∫ y in Ici b, w y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator w y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (show Ici b ⊆ Ioi (0 : ℝ) from fun y hy => hb.trans_le hy)]
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ z in standardStrip, f z := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
      (integral_standardStrip_eq_iterated hfc).symm
  have hfi : (∫ z in standardStrip, f z) = ∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2 := by
    change (∫ z in standardStrip, H.indicator (fun z => ‖surfaceL2Lift u z‖ ^ 2) z) = _
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  calc
    _ = ∫ y in Ioi (0 : ℝ), q y := hqi.symm
    _ ≤ ∫ y in Ioi (0 : ℝ), g y := integral_mono_ae hq hg
      (hdom.mono (fun y hy => (le_abs_self (q y)).trans hy))
    _ = ∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2 := hgi.trans hfi
    _ ≤ _ := surfaceL2Lift_highStrip_square_mass_le hN u hb

lemma surfaceL2Lift_fourier_integrable_quotient_sq {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) (Ici b) :=
  (surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le hN u n hb).1

lemma surfaceL2Lift_fourier_quotient_square_mass_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    (∫ y in Ici b, ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 :=
  (surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le hN u n hb).2

end Erdos287.MaassPoincare
