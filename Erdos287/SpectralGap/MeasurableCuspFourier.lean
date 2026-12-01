module

public import Erdos287.SpectralGap.StripMean

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Every measurable function with genuine cusp-strip `L²` mass has almost-everywhere `L²`
horocycle slices, by the actual hyperbolic product coordinates. -/
lemma measurable_cusp_horocycle_memLp_ae {F : UpperHalfPlane → ℂ} (hF : Measurable F)
    {b : ℝ} (hb : 0 < b) (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    ∀ᵐ y ∂volume.restrict (Ici b), MemLp (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩))
      2 (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hMc := Complex.ofRealCLM.integrable_comp hMass
  have hcoord := (integrable_highStrip_iff_coordinate hb _).mp hMc
  filter_upwards [hcoord.prod_left_ae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  have hyp := hb.trans_le hyb
  have he (x : ℝ) : (coordinateAreaIntegrand (fun z => Complex.ofRealCLM (‖F z‖ ^ 2)) (x, y)).re =
      (1 / y ^ 2) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
    change ((1 / y ^ 2 : ℝ) • ((‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  have hweighted : Integrable (fun x : ℝ => (1 / y ^ 2) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    apply hy.re.congr
    filter_upwards [] with x
    exact he x
  have hsq : Integrable (fun x : ℝ => ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    convert hweighted.const_mul (y ^ 2) using 1
    funext x
    field_simp [hyp.ne']
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr hsq
  exact (hF.comp (measurable_ofComplex_chart.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_id.prodMk measurable_const)))).aestronglyMeasurable

/-- The actual weighted Fourier-tail mass is bounded by the actual strip mass for every
measurable `L²` function, without surface smoothness. -/
theorem measurable_cusp_fourier_tail {F : UpperHalfPlane → ℂ} (hF : Measurable F)
    (n : ℤ) {b : ℝ} (hb : 0 < b)
    (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (fun y => ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) ≤
        ∫ z in highStrip b, ‖F z‖ ^ 2 := by
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 := by
    field_simp [z.im_pos.ne']
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]; exact hMass)
  simp_rw [hcancel] at hM
  have hmeas := ((heightFourierCoefficient_measurable hF n).div Complex.measurable_ofReal).norm.pow_const 2
  have hnorm (y : ℝ) : ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2 =
      (1 / y ^ 2) * ‖heightFourierCoefficient F n y‖ ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hbound : ∀ᵐ y ∂volume.restrict (Ici b),
      ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2 ≤ (1 / y ^ 2) * horizontalMass F y := by
    filter_upwards [measurable_cusp_horocycle_memLp_ae hF hb hMass] with y hy
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (norm_heightFourierCoefficient_sq_le F n y hy)
      (one_div_nonneg.mpr (sq_nonneg _))
  have hI : IntegrableOn (fun y => ‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2) (Ici b) := by
    apply hM.1.mono' hmeas.aestronglyMeasurable
    filter_upwards [hbound] with y hy
    change ‖‖heightFourierCoefficient F n y / (y : ℂ)‖ ^ 2‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨hI, (integral_mono_ae hI hM.1 hbound).trans_eq hM.2⟩

theorem normalizedL2Cusp_fourier_tail {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) n y / (y : ℂ)‖ ^ 2)
        (Ici b) ∧
      (∫ y in Ici b, ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) n y / (y : ℂ)‖ ^ 2) ≤
        ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖u‖ ^ 2 := by
  have hm := normalizedL2CuspLift_integrable_and_mass_le hN g u hb
  have hh := measurable_cusp_fourier_tail (normalizedL2CuspLift_measurable hN g u) n hb hm.1
  exact ⟨hh.1, hh.2.trans hm.2⟩

theorem normalizedL2Cusp_fourier_locallyIntegrable {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    LocallyIntegrableOn (heightFourierCoefficient (normalizedL2CuspLift hN g u) n) (Ioi (0 : ℝ)) := by
  intro y hy
  change 0 < y at hy
  let b := y / 2
  let B := y + 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨Icc b B, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by dsimp [b]; linarith)
    (by dsimp [B]; linarith)), ?_⟩
  let c := heightFourierCoefficient (normalizedL2CuspLift hN g u) n
  have hm := heightFourierCoefficient_measurable (normalizedL2CuspLift_measurable hN g u) n
  have hi : IntegrableOn (fun t => ‖c t / (t : ℂ)‖ ^ 2) (Icc b B) :=
    (normalizedL2Cusp_fourier_tail hN g u n hb).1.mono_set (fun t ht => ht.1)
  have hiw : IntegrableOn (fun t => t ^ 2 * ‖c t / (t : ℂ)‖ ^ 2) (Icc b B) := by
    apply hi.bdd_mul (measurable_id.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb.le.trans ht.1) ht.2 2
  have hisq : IntegrableOn (fun t => ‖c t‖ ^ 2) (Icc b B) := by
    apply hiw.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [(hb.trans_le ht.1).ne']
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hisq).integrable (by norm_num)

end

end Erdos287.SpectralGap
