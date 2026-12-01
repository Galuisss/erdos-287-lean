import Erdos287.ClassicalDI.NonSpectral.Density.Integral
import Erdos287.RootDistributionReduction.TotientMain.ExclusionBound

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin Erdos287.SinglePrimeMoment
open Erdos287.PairPrimeMoment.TotientMain

def eulerIntegrand {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (h δ N : ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  Moments145.Analytic.kernelDensityPair k h δ z * eulerProduct W N
    (fun j ↦ z.1 (e (.inr j))) (fun j ↦ z.2 (e (.inr j)))

theorem eulerIntegrand_integrable {k m n : ℕ} (W : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    {h N : ℝ} (hh : 0 < h) (δ : ℝ) (hN : 1 < N) (hv : 1 ≤ Real.log N) :
    Integrable (eulerIntegrand W e h δ N) := by
  have he : Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) ↦
      ((fun j : Fin n ↦ z.1 (e (.inr j))), fun j : Fin n ↦ z.2 (e (.inr j)))) := by fun_prop
  have hlocal := (totientEulerProduct_continuous (n := n) (W := W) hN).comp he
  have hkernel : Continuous (Moments145.Analytic.kernelDensityPair k h δ) :=
    ((Moments145.Analytic.kernelMellinDensity_continuous k hh δ).comp continuous_fst).mul
      ((Moments145.Analytic.kernelMellinDensity_continuous k hh δ).comp continuous_snd)
  have hm : Continuous (eulerIntegrand W e h δ N) := hkernel.mul hlocal
  apply ((Moments145.Analytic.kernelDensityPair_integrable k hh δ).norm.mul_const ((1 + Real.log N) ^ (12 * n))).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    rw [eulerIntegrand, norm_mul]
    exact mul_le_mul_of_nonneg_left (totientEulerProduct_norm_le hN hv _ _) (norm_nonneg _)

def normalizedMain {n : ℕ} (W : ℕ) (lam : (Fin n → ℕ) →₀ ℝ) : ℂ :=
  (W.totient : ℂ) * (finiteMain W lam : ℂ)

theorem normalizedMain_eq_integral {k m n : ℕ} {W : ℕ} (hW : 0 < W)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    normalizedMain W (markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)) =
      ∫ z, eulerIntegrand W e h δ N z := by
  rw [normalizedMain, finiteMain_eq_eulerProduct_integral W e hh hN]
  have hφ : (W.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hW).ne'
  simp only [← mul_assoc, mul_inv_cancel₀ hφ, one_mul, eulerIntegrand, eulerProduct]

/-- Stability of the complete signed BFM density, uniformly over Mellin frequencies. -/
theorem normalizedMain_large_prime_exclusion_error {k m n W q : ℕ} (hW : 0 < W)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {h δ N y : ℝ} (hh : 0 < h)
    (hN : 1 < N) (hv : 1 ≤ Real.log N) (hq : q ≠ 0) (hy : 1 < y)
    (hprimes : ∀ p ∈ excludedPrimes W q, y ≤ (p : ℝ))
    (hsmall : 3 * n * Real.log q / ((y - 1) * Real.log 2) ≤ 1) :
    ‖normalizedMain W (markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN)) -
      normalizedMain (W * q) (markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN))‖ ≤
      (6 * n * Real.log q / ((y - 1) * Real.log 2)) * (1 + Real.log N) ^ (12 * n) *
        ∫ z, ‖Moments145.Analytic.kernelDensityPair k h δ z‖ := by
  rw [normalizedMain_eq_integral hW e hh hN,
    normalizedMain_eq_integral (Nat.mul_pos hW (Nat.pos_of_ne_zero hq)) e hh hN,
    ← integral_sub (eulerIntegrand_integrable W e hh δ hN hv)
      (eulerIntegrand_integrable (W * q) e hh δ hN hv)]
  let C := (6 * (n : ℝ) * Real.log q / ((y - 1) * Real.log 2)) * (1 + Real.log N) ^ (12 * n)
  calc
    _ ≤ ∫ z, C * ‖Moments145.Analytic.kernelDensityPair k h δ z‖ := by
      apply norm_integral_le_of_norm_le ((Moments145.Analytic.kernelDensityPair_integrable k hh δ).norm.const_mul C)
      exact Eventually.of_forall fun z ↦ by
        simp only [eulerIntegrand, ← mul_sub, norm_mul]
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left
          (eulerProduct_large_prime_exclusion_error hN hv hq hy hprimes hsmall _ _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _


end
end Erdos287.ClassicalDI.NonSpectral.Density
