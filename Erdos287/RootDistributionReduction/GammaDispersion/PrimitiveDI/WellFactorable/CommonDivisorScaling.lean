import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellinFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

theorem schwartz_fourier_dilate (ψ θ : 𝓢(ℝ, ℂ)) (d a : ℝ) (hd : 0 < d)
    (hψ : ∀ x : ℝ, ψ x = θ (d * x)) :
    (𝓕 ψ) a = (d : ℂ)⁻¹ * (𝓕 θ) (a / d) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hh := Measure.integral_comp_mul_left (fun x : ℝ ↦
    Complex.exp (((-2 * Real.pi * x * (a / d) : ℝ) : ℂ) * Complex.I) * θ x) d
  rw [abs_of_pos (inv_pos.mpr hd)] at hh
  simp only [Complex.real_smul, Complex.ofReal_inv] at hh
  apply Eq.trans _ hh
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    have he : -2 * Real.pi * (d * x) * (a / d) = -2 * Real.pi * x * a := by
      field_simp [hd.ne'] <;> ring
    simp only [he, hψ]

theorem pairProductSchwartz_common_dilate (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (d m n : ℕ) (hd : 0 < d) (u : ℝ) :
    pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ (d * m) (d * n) u =
      pairProductSchwartz rPhi r (mul_pos (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd) hM)
        w₁ L₁ R₁ w₂ L₂ R₂ m n ((d : ℝ) * u) := by
  rw [pairProductSchwartz_apply, pairProductSchwartz_apply]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (d : ℝ) * u / ((d : ℝ) * M) = u / M := by field_simp [hdR, hM.ne']
  have hm : u * ((d * m : ℕ) : ℝ) = (d : ℝ) * u * m := by push_cast; ring
  have hn : u * ((d * n : ℕ) : ℝ) = (d : ℝ) * u * n := by push_cast; ring
  rw [he, hm, hn]

theorem pairProductSchwartz_common_fourier_period (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (d m n : ℕ) (hd : 0 < d) (q h : ℝ) :
    (q : ℂ)⁻¹ * (𝓕 (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ (d * m) (d * n))) (h / q) =
      (((d : ℝ) * q : ℝ) : ℂ)⁻¹ *
        (𝓕 (pairProductSchwartz rPhi r (mul_pos (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd) hM)
          w₁ L₁ R₁ w₂ L₂ R₂ m n)) (h / ((d : ℝ) * q)) := by
  rw [schwartz_fourier_dilate _ _ (d : ℝ) (h / q) (by exact_mod_cast hd)
    (pairProductSchwartz_common_dilate rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ d m n hd)]
  have he : (h / q) / (d : ℝ) = h / ((d : ℝ) * q) := by
    rw [div_div]
    congr 1
    ring
  rw [he, Complex.ofReal_mul, mul_inv_rev] <;> ring

end

end Erdos287.PairPrimeMoment
