module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.FiniteFourier

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

def typeIISharedDoubleKernel (ψ : 𝓢(ℝ, ℂ)) (a j h z v : ℝ) : ℂ :=
  typeIISharedExp (-h * z) *
    (((|a| : ℝ) : ℂ) * (𝓕 ψ) (a * v) * typeIISharedExp (j * z * v))

theorem typeIISharedDoubleKernel_norm (ψ : 𝓢(ℝ, ℂ)) (a j h z v : ℝ) :
    ‖typeIISharedDoubleKernel ψ a j h z v‖ = |a| * ‖(𝓕 ψ) (a * v)‖ := by
  simp only [typeIISharedDoubleKernel, norm_mul, typeIISharedExp_norm, one_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_abs]

theorem typeIISharedDoubleKernel_integrable (ψ : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : a ≠ 0)
    (j h U : ℝ) :
    Integrable (fun p : ℝ × ℝ => typeIISharedDoubleKernel ψ a j h p.1 p.2)
      ((volume.restrict (Ioc 0 U)).prod volume) := by
  have hz : Integrable (fun _z : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 U)) := integrable_const 1
  have hv : Integrable (fun v : ℝ => |a| * ‖(𝓕 ψ) (a * v)‖) :=
    ((𝓕 ψ).integrable.norm.comp_mul_left' ha).const_mul |a|
  apply (hz.mul_prod hv).mono'
  · apply Continuous.aestronglyMeasurable
    unfold typeIISharedDoubleKernel typeIISharedExp
    fun_prop
  · exact Filter.Eventually.of_forall fun p => by
      simpa only [one_mul] using (typeIISharedDoubleKernel_norm ψ a j h p.1 p.2).le

theorem typeIIShared_double_fourier (ψ : 𝓢(ℝ, ℂ)) {M C s t j B U : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hs : 0 < s) (ht : t ≠ 0) (hj : j = t * s)
    (hψ : Function.support (ψ : ℝ → ℂ) ⊆ Ioc 0 B)
    (hU : B / (C * s / M) ≤ U) (h : ℝ) :
    ((M / (C * s) : ℝ) : ℂ) * (𝓕 ψ) (M * h / (C * s)) =
      ∫ z in Ioc 0 U, typeIISharedExp (-h * z) *
        ∫ v : ℝ, (((|M * t / C| : ℝ) : ℂ) * (𝓕 ψ) (M * t / C * v) *
          typeIISharedExp (j * z * v)) := by
  let k : ℝ := C * s / M
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : M * t / C ≠ 0 := div_ne_zero (mul_ne_zero hM.ne' ht) hC.ne'
  have harg : h / k = M * h / (C * s) := by dsimp [k]; field_simp
  have hscalar : ((M / (C * s) : ℝ) : ℂ) = (k : ℂ)⁻¹ := by
    dsimp [k]
    push_cast
    field_simp
  calc
    _ = (k : ℂ)⁻¹ * (𝓕 ψ) (h / k) := by rw [harg, hscalar]
    _ = ∫ z in Ioc 0 U, typeIISharedExp (-h * z) * ψ (k * z) :=
      typeIIShared_finite_fourier ψ hk hψ hU h
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      rw [typeIIShared_scaled_inverse ψ ha (j * z)]
      have he : j * z / (M * t / C) = k * z := by
        rw [hj]
        dsimp [k]
        field_simp <;> ring
      rw [he]

end
end Erdos287.PairPrimeMoment
