module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.DoubleFourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

def typeIISharedProfileEnvelope (K A a₀ v : ℝ) : ℝ := A * K / (1 + (a₀ * v) ^ 2)

theorem typeIISharedProfileEnvelope_integrable (K A : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Integrable (typeIISharedProfileEnvelope K A a₀) := by
  change Integrable (fun v : ℝ => A * K / (1 + (a₀ * v) ^ 2))
  simpa only [div_eq_mul_inv] using
    (integrable_inv_one_add_sq.comp_mul_left' ha₀.ne').const_mul (A * K)

theorem typeIISharedProfileEnvelope_integral (K A : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∫ v : ℝ, typeIISharedProfileEnvelope K A a₀ v) = A * K * Real.pi / a₀ := by
  simp only [typeIISharedProfileEnvelope, div_eq_mul_inv]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun w : ℝ => (1 + w ^ 2)⁻¹) a₀,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr ha₀)]
  ring

theorem typeIIShared_scaled_fourier_envelope (ψ : 𝓢(ℝ, ℂ)) {K A a a₀ : ℝ}
    (hK : 0 ≤ K) (ha₀ : 0 < a₀) (hmin : a₀ ≤ |a|) (hmax : |a| ≤ A)
    (hψ : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖(𝓕 ψ) y‖ ≤ K) (v : ℝ) :
    |a| * ‖(𝓕 ψ) (a * v)‖ ≤ typeIISharedProfileEnvelope K A a₀ v := by
  have hh : a₀ * |v| ≤ |a * v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hmin (abs_nonneg v)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ a₀ * |v|) hh 2
  have hden : 1 + (a₀ * v) ^ 2 ≤ (1 + |a * v|) ^ 2 := by
    calc
      _ = 1 + (a₀ * |v|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ 1 + |a * v| ^ 2 := add_le_add le_rfl hs
      _ ≤ _ := by nlinarith only [abs_nonneg (a * v)]
  have hw : (1 + (a₀ * v) ^ 2) * ‖(𝓕 ψ) (a * v)‖ ≤ K :=
    (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans (hψ (a * v))
  apply (le_div_iff₀ (by positivity : 0 < 1 + (a₀ * v) ^ 2)).mpr
  calc
    _ = |a| * ((1 + (a₀ * v) ^ 2) * ‖(𝓕 ψ) (a * v)‖) := by ring
    _ ≤ |a| * K := mul_le_mul_of_nonneg_left hw (abs_nonneg a)
    _ ≤ A * K := mul_le_mul_of_nonneg_right hmax hK

theorem typeIISharedDoubleKernel_envelope (ψ : 𝓢(ℝ, ℂ)) {K A a a₀ : ℝ}
    (hK : 0 ≤ K) (ha₀ : 0 < a₀) (hmin : a₀ ≤ |a|) (hmax : |a| ≤ A)
    (hψ : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖(𝓕 ψ) y‖ ≤ K) (j h z v : ℝ) :
    ‖typeIISharedDoubleKernel ψ a j h z v‖ ≤ typeIISharedProfileEnvelope K A a₀ v := by
  rw [typeIISharedDoubleKernel_norm]
  exact typeIIShared_scaled_fourier_envelope ψ hK ha₀ hmin hmax hψ v

end
end Erdos287.PairPrimeMoment
