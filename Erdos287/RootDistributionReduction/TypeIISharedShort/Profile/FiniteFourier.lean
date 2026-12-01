module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.ScaledInverse

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem typeIIShared_scaled_fourier (ψ : 𝓢(ℝ, ℂ)) {k : ℝ} (hk : 0 < k) (h : ℝ) :
    (∫ z : ℝ, typeIISharedExp (-h * z) * ψ (k * z)) =
      (k : ℂ)⁻¹ * (𝓕 ψ) (h / k) := by
  let g : ℝ → ℂ := fun y => typeIISharedExp (-(h / k) * y) * ψ y
  have hc := Measure.integral_comp_mul_left g k
  have hg : (∫ y : ℝ, g y) = (𝓕 ψ) (h / k) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp only [g, typeIISharedExp, smul_eq_mul]
      congr 2
      congr 1
      ring
  calc
    _ = ∫ z : ℝ, g (k * z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp only [g]
        rw [show -(h / k) * (k * z) = -h * z by field_simp]
    _ = |k⁻¹| • ∫ y : ℝ, g y := hc
    _ = _ := by
      rw [hg, abs_of_pos (inv_pos.mpr hk), Complex.real_smul, Complex.ofReal_inv]

theorem typeIIShared_finite_fourier (ψ : 𝓢(ℝ, ℂ)) {B U k : ℝ}
    (hk : 0 < k) (hψ : Function.support (ψ : ℝ → ℂ) ⊆ Ioc 0 B)
    (hU : B / k ≤ U) (h : ℝ) :
    (k : ℂ)⁻¹ * (𝓕 ψ) (h / k) =
      ∫ z in Ioc 0 U, typeIISharedExp (-h * z) * ψ (k * z) := by
  rw [← typeIIShared_scaled_fourier ψ hk h]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hzero : ψ (k * z) = 0 := by
    by_contra hh
    have hs := hψ hh
    have hz0 : 0 < z := (mul_pos_iff_of_pos_left hk).mp hs.1
    have hzu : z ≤ B / k := (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using hs.2)
    exact hz (mem_Ioc.mpr ⟨hz0, hzu.trans hU⟩)
  rw [hzero, mul_zero]

end
end Erdos287.PairPrimeMoment
