module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

def typeIISharedExp (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem typeIISharedExp_norm (x : ℝ) : ‖typeIISharedExp x‖ = 1 := by
  rw [typeIISharedExp, Complex.norm_exp]
  simp

theorem typeIIShared_scaled_inverse (ψ : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ v : ℝ, ((|a| : ℝ) : ℂ) * (𝓕 ψ) (a * v) * typeIISharedExp (b * v)) = ψ (b / a) := by
  let g : ℝ → ℂ := fun v => typeIISharedExp ((b / a) * v) * (𝓕 ψ) v
  have hi := DFunLike.congr_fun
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) ψ) (b / a)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  have hinv : (∫ v : ℝ, g v) = ψ (b / a) := by
    simpa only [g, typeIISharedExp, Real.inner_apply, smul_eq_mul, mul_comm] using hi
  have hc := Measure.integral_comp_mul_left g a
  calc
    _ = ((|a| : ℝ) : ℂ) * ∫ v : ℝ, g (a * v) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        dsimp only [g]
        rw [show b / a * (a * v) = b * v by field_simp]
        ring
    _ = ((|a| : ℝ) : ℂ) * (|a⁻¹| • ∫ v : ℝ, g v) := by rw [hc]
    _ = ∫ v : ℝ, g v := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, abs_inv,
        mul_inv_cancel₀ (abs_ne_zero.mpr ha), Complex.ofReal_one, one_mul]
    _ = _ := hinv

end
end Erdos287.PairPrimeMoment
