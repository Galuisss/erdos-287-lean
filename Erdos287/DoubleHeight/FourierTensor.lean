module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! An absolutely integrable Fourier tensor decomposition on a concrete logarithmic height plane. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set FourierTransform
open scoped FourierTransform RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def logProbe (χ : ℝ → ℝ) (t u : ℝ) : ℂ :=
  (χ u : ℂ) * Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)

def tensorCharacter (ξ : Plane) (u v : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (ξ 0 * u + ξ 1 * v) : ℝ) : ℂ) * Complex.I)

lemma logProbe_norm (χ : ℝ → ℝ) (t u : ℝ) : ‖logProbe χ t u‖ = |χ u| := by
  simp only [logProbe, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma tensorCharacter_norm (ξ : Plane) (u v : ℝ) : ‖tensorCharacter ξ u v‖ = 1 := by
  simp [tensorCharacter, Complex.norm_exp, Complex.mul_re]

lemma star_logProbe (χ : ℝ → ℝ) (t u : ℝ) : star (logProbe χ t u) = logProbe χ (-t) u := by
  simp only [logProbe, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma logProbe_tensor (χ ψ : ℝ → ℝ) (ξ : Plane) (u v : ℝ) :
    logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v) =
      ((χ u * ψ v : ℝ) : ℂ) * tensorCharacter ξ u v := by
  rw [star_logProbe, neg_neg]
  let z := (((2 * Real.pi * ξ 0 * u : ℝ) : ℂ) * Complex.I)
  let w := (((2 * Real.pi * ξ 1 * v : ℝ) : ℂ) * Complex.I)
  change (χ u : ℂ) * Complex.exp z * ((ψ v : ℂ) * Complex.exp w) = _
  calc
    _ = ((χ u * ψ v : ℝ) : ℂ) * (Complex.exp z * Complex.exp w) := by push_cast; ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      unfold tensorCharacter
      congr 1
      dsimp only [z, w]
      push_cast
      ring

lemma fourier_tensor_integrable (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ) (u v : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * (logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v))) := by
  have hc : Continuous (fun ξ : Plane => (𝓕 B) ξ * (logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v))) := by
    unfold logProbe
    fun_prop
  have hF : Integrable (fun ξ : Plane => (𝓕 B) ξ) (volume : Measure Plane) := (𝓕 B).integrable
  apply ((hF.norm).mul_const (|χ u| * |ψ v|)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [norm_mul, norm_mul, norm_star, logProbe_norm, logProbe_norm])

lemma fourier_inverse_tensor (B : SchwartzMap Plane ℂ) (u v : ℝ) :
    (∫ ξ : Plane, tensorCharacter ξ u v * (𝓕 B) ξ) = B !₂[u, v] := by
  have hi0 : (𝓕⁻ (𝓕 B : SchwartzMap Plane ℂ) : SchwartzMap Plane ℂ) = B := fourierInv_fourier_eq B
  have hi := congrArg (fun f : SchwartzMap Plane ℂ => f !₂[u, v]) hi0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  have hinner (ξ : Plane) : inner ℝ ξ !₂[u, v] = ξ 0 * u + ξ 1 * v := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.inner_apply]
  simpa only [hinner, smul_eq_mul, tensorCharacter] using hi

/-- Smooth compact logarithmic kernels are genuine L1 averages of separated compact probes. -/
theorem fourier_tensor_decomposition (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχ : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψ : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) (u v : ℝ) :
    B !₂[u, v] = ∫ ξ : Plane, (𝓕 B) ξ * (logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v)) := by
  calc
    _ = ((χ u * ψ v : ℝ) : ℂ) * B !₂[u, v] := by
      by_cases hz : B !₂[u, v] = 0
      · simp only [hz, mul_zero]
      · rw [hχ u v hz, hψ u v hz, one_mul, Complex.ofReal_one, one_mul]
    _ = ((χ u * ψ v : ℝ) : ℂ) * ∫ ξ : Plane, tensorCharacter ξ u v * (𝓕 B) ξ := by
      rw [fourier_inverse_tensor]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ξ => by dsimp only; rw [logProbe_tensor]; ring)

end
end Erdos287.DoubleHeight
