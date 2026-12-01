import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

theorem twistedPhi_norm (r : ℕ) (τ x : ℝ) :
    ‖twistedPhi r τ x‖ = ‖DICutoff.schwartzPhi r x‖ := by
  rw [twistedPhi, norm_mul, physicalLogPhase_norm, mul_one]

def productMellinFourierKernel (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M m n a x : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I) *
    (productWindowMellinKernel g₁ g₂ M m n p.1 p.2 *
      twistedPhi r (2 * Real.pi * (p.1 - p.2)) (x / M))

theorem productMellinFourierKernel_norm (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M m n a x : ℝ) (p : ℝ × ℝ) :
    ‖productMellinFourierKernel r g₁ g₂ M m n a x p‖ =
      ‖DICutoff.schwartzPhi r (x / M)‖ * (‖(𝓕 g₁) p.1‖ * ‖(𝓕 g₂) p.2‖) := by
  simp only [productMellinFourierKernel, norm_mul, productWindowMellinKernel_norm, twistedPhi_norm]
  have he : ‖Complex.exp (((-2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [he]
  ring

theorem productMellinFourierKernel_integrable (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) (m n a : ℝ) :
    Integrable (fun z : ℝ × (ℝ × ℝ) ↦ productMellinFourierKernel r g₁ g₂ M m n a z.1 z.2)
      (volume.prod (volume.prod volume)) := by
  have hx : Integrable (fun x : ℝ ↦ ‖DICutoff.schwartzPhi r (x / M)‖) volume :=
    (DICutoff.schwartzPhi r).integrable.norm.comp_div hM.ne'
  have hg₁ : Integrable (fun s : ℝ ↦ ‖(𝓕 g₁) s‖) volume := (𝓕 g₁).integrable.norm
  have hg₂ : Integrable (fun t : ℝ ↦ ‖(𝓕 g₂) t‖) volume := (𝓕 g₂).integrable.norm
  apply (hx.mul_prod (hg₁.mul_prod hg₂)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold productMellinFourierKernel productWindowMellinKernel twistedPhi physicalLogPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun z ↦ (productMellinFourierKernel_norm r g₁ g₂ M m n a z.1 z.2).le

theorem productMellinFourierKernel_section_integrable (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M m n a x : ℝ) :
    Integrable (productMellinFourierKernel r g₁ g₂ M m n a x) (volume.prod volume) := by
  have hg₁ : Integrable (fun s : ℝ ↦ ‖(𝓕 g₁) s‖) volume := (𝓕 g₁).integrable.norm
  have hg₂ : Integrable (fun t : ℝ ↦ ‖(𝓕 g₂) t‖) volume := (𝓕 g₂).integrable.norm
  apply ((hg₁.mul_prod hg₂).const_mul ‖DICutoff.schwartzPhi r (x / M)‖).mono'
  · apply Measurable.aestronglyMeasurable
    unfold productMellinFourierKernel productWindowMellinKernel twistedPhi physicalLogPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun p ↦ (productMellinFourierKernel_norm r g₁ g₂ M m n a x p).le

theorem twistedPhi_fourier_scale (r : ℕ) (τ a : ℝ) {M : ℝ} (hM : 0 < M) :
    (∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I) *
      twistedPhi r τ (x / M)) = (M : ℂ) * (𝓕 (twistedSchwartzPhi r τ)) (M * a) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have h := Measure.integral_comp_div (fun x : ℝ ↦
    Complex.exp (((-2 * Real.pi * x * (M * a) : ℝ) : ℂ) * Complex.I) * twistedPhi r τ x) M
  rw [abs_of_pos hM] at h
  change (∫ x : ℝ, Complex.exp (((-2 * Real.pi * (x / M) * (M * a) : ℝ) : ℂ) * Complex.I) *
      twistedPhi r τ (x / M)) = (M : ℂ) *
        ∫ y : ℝ, Complex.exp (((-2 * Real.pi * y * (M * a) : ℝ) : ℂ) * Complex.I) * twistedPhi r τ y at h
  apply Eq.trans _ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    congr 2
    congr 1
    field_simp

theorem productMellinFourierKernel_integral (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) (m n a : ℝ) (p : ℝ × ℝ) :
    (∫ x : ℝ, productMellinFourierKernel r g₁ g₂ M m n a x p) =
      productWindowMellinKernel g₁ g₂ M m n p.1 p.2 * (M : ℂ) *
        (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * a) := by
  unfold productMellinFourierKernel
  conv_lhs => arg 2; ext x; rw [mul_left_comm]
  rw [integral_const_mul, twistedPhi_fourier_scale r _ a hM]
  ring

theorem productWindowMellinFourier_integrable (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M : ℝ} (hM : 0 < M) (m n a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ productWindowMellinKernel g₁ g₂ M m n p.1 p.2 * (M : ℂ) *
      (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))) (M * a)) (volume.prod volume) := by
  have h := (productMellinFourierKernel_integrable r g₁ g₂ hM m n a).integral_prod_right
  convert h using 1
  ext p
  exact (productMellinFourierKernel_integral r g₁ g₂ hM m n a p).symm

/-- Fourier/Fubini for the actual two moving product windows, with both independent
Mellin columns and the original physical long cutoff retained. -/
theorem pairProductSchwartz_fourier_mellin (rPhi r : ℕ) {M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ}
    (hM : 0 < M) (hw₁ : 0 < w₁) (hL₁ : 0 < L₁) (hR₁ : 0 < R₁)
    (hw₂ : 0 < w₂) (hL₂ : 0 < L₂) (hR₂ : 0 < R₂)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : ℝ) :
    (𝓕 (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n)) a =
      ∫ s : ℝ, ∫ t : ℝ,
        productWindowMellinKernel (typeILogWindowSchwartz r hw₁ hL₁ hR₁)
          (typeILogWindowSchwartz r hw₂ hL₂ hR₂) M m n s t * (M : ℂ) *
            (𝓕 (twistedSchwartzPhi rPhi (2 * Real.pi * (s - t)))) (M * a) := by
  let g₁ := typeILogWindowSchwartz r hw₁ hL₁ hR₁
  let g₂ := typeILogWindowSchwartz r hw₂ hL₂ hR₂
  let F := productMellinFourierKernel rPhi g₁ g₂ M m n a
  have hF := productMellinFourierKernel_integrable rPhi g₁ g₂ hM m n a
  have he (x : ℝ) : Complex.exp (((-2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I) *
      pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n x =
        ∫ p : ℝ × ℝ, F x p ∂(volume.prod volume) := by
    rw [pairProductSchwartz_mellin rPhi r hM hw₁ hL₁ hR₁ hw₂ hL₂ hR₂ m n hm hn x]
    simp_rw [← integral_const_mul]
    exact (integral_prod _ (productMellinFourierKernel_section_integrable rPhi g₁ g₂ M m n a x)).symm
  have ho := hF.integral_prod_right
  calc
    _ = ∫ x : ℝ, ∫ p : ℝ × ℝ, F x p ∂(volume.prod volume) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp only [smul_eq_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, F x p ∂volume ∂(volume.prod volume) := integral_integral_swap hF
    _ = _ := by
      rw [integral_prod _ ho]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s ↦ by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t ↦ productMellinFourierKernel_integral rPhi g₁ g₂ hM m n a (s, t)

end

end Erdos287.PairPrimeMoment
