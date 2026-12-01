import Erdos287.DoubleHeight.NativeProfiles

/-! The actual diagonal term in the compact double-height Fourier tensor average. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial SpectralProbe
open scoped Topology FourierTransform ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def tensorDiagonal (χ ψ : ℝ → ℝ) (ξ : Plane) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) •
    (nativeTensorProbe χ (ξ 0) r * star (nativeTensorProbe ψ (-ξ 1) r))

def doubleDiagonal (B : SchwartzMap Plane ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) •
    B !₂[Real.log (2 * Real.pi * r), Real.log (2 * Real.pi * r)]

lemma tensorDiagonal_eq_log (χ ψ : ℝ → ℝ) (ξ : Plane) :
    tensorDiagonal χ ψ ξ = ∫ t : ℝ, logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t) := by
  unfold tensorDiagonal nativeTensorProbe
  rw [complex_logIntegral_dilate (fun a => positiveProbe χ (ξ 0) a * star (positiveProbe ψ (-ξ 1) a))
    (by positivity : 0 < 2 * Real.pi)]
  calc
    _ = ∫ r in Ioi (0 : ℝ), r⁻¹ •
        (logProbe χ (ξ 0) (Real.log r) * star (logProbe ψ (-ξ 1) (Real.log r))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [positiveProbe, ite_eq_left (show 0 < r from hr), one_div]
    _ = _ := integral_comp_log_Ioi_zero (fun t : ℝ => logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t))

lemma doubleDiagonal_eq_log (B : SchwartzMap Plane ℂ) :
    doubleDiagonal B = ∫ t : ℝ, B !₂[t, t] := by
  unfold doubleDiagonal
  rw [complex_logIntegral_dilate (fun a => B !₂[Real.log a, Real.log a]) (by positivity : 0 < 2 * Real.pi)]
  simpa only [one_div] using integral_comp_log_Ioi_zero (fun t : ℝ => B !₂[t, t])

lemma integrable_diagonalTensor (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) :
    Integrable (fun p : Plane × ℝ => (𝓕 B) p.1 *
      (logProbe χ (p.1 0) p.2 * star (logProbe ψ (-p.1 1) p.2))) := by
  have hbase : Integrable (fun t : ℝ => |χ t| * |ψ t|) :=
    (hχ.abs.mul hψ.abs).integrable_of_hasCompactSupport hcχ.abs.mul_right
  have hF : Integrable (fun ξ : Plane => (𝓕 B) ξ) (volume : Measure Plane) := (𝓕 B).integrable
  have hmajor := hF.norm.mul_prod hbase
  have hm : Continuous (fun p : Plane × ℝ => (𝓕 B) p.1 *
      (logProbe χ (p.1 0) p.2 * star (logProbe ψ (-p.1 1) p.2))) := by
    unfold logProbe
    fun_prop
  apply hmajor.mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by rw [norm_mul, norm_mul, norm_star, logProbe_norm, logProbe_norm])

lemma integrable_tensorDiagonal_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * tensorDiagonal χ ψ ξ) := by
  have hh := (integrable_diagonalTensor B hχ hψ hcχ).integral_prod_left
  change Integrable (fun ξ : Plane => ∫ t : ℝ, (𝓕 B) ξ *
    (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t))) at hh
  simpa only [integral_const_mul, tensorDiagonal_eq_log] using hh

/-- Fourier tensor averaging recovers the true diagonal height pairing exactly. -/
theorem doubleDiagonal_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    doubleDiagonal B = ∫ ξ : Plane, (𝓕 B) ξ * tensorDiagonal χ ψ ξ := by
  rw [doubleDiagonal_eq_log]
  calc
    _ = ∫ t : ℝ, ∫ ξ : Plane, (𝓕 B) ξ *
        (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => fourier_tensor_decomposition B χ ψ hχone hψone t t)
    _ = ∫ ξ : Plane, ∫ t : ℝ, (𝓕 B) ξ *
        (logProbe χ (ξ 0) t * star (logProbe ψ (-ξ 1) t)) :=
      (integral_integral_swap (integrable_diagonalTensor B hχ hψ hcχ)).symm
    _ = _ := by simp only [integral_const_mul, tensorDiagonal_eq_log]

end

end Erdos287.DoubleHeight
