import Erdos287.KuznetsovRadial.InverseWatson

/-! A uniform integrable physical-product inverse on every bounded real-order strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

lemma realK_order_cap {r R x : ℝ} (hx : 0 < x) (hR : |r| ≤ R) :
    SpectralKernel.K r x ≤ SpectralKernel.K R x := by
  have hR0 : 0 ≤ R := (abs_nonneg r).trans hR
  apply integral_mono (SpectralKernel.integrable_integrand r hx) (SpectralKernel.integrable_integrand R hx)
  intro u
  unfold SpectralKernel.integrand
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg hR0]
  exact mul_le_mul_of_nonneg_right hR (abs_nonneg u)

lemma watsonBoundConstant_order_cap (ν : ℂ) {A p : ℝ} (hp : 0 < p) (hν : |ν.re| ≤ A) :
    watsonBoundConstant ν p ≤ 1 + 3 * SpectralKernel.K (A + 2) (p / 2) := by
  have h0 := realK_order_cap (half_pos hp) (hν.trans (by linarith : A ≤ A + 2))
  have h1 : abs (|ν.re| + 1) ≤ A + 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h2 : abs (|ν.re| + 2) ≤ A + 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hh1 := realK_order_cap (half_pos hp) h1
  have hh2 := realK_order_cap (half_pos hp) h2
  unfold watsonBoundConstant
  linarith

def inverseWatsonFourierCoefficient (A p : ℝ) : ℝ :=
  (1 + (4 * Real.pi ^ 2)⁻¹ * (p ^ 2 + 4 * p + 4)) *
    (1 + 3 * SpectralKernel.K (2 * A + 2) (p / 2)) *
      ∫ s : ℝ, Real.exp (-(p / 2) * |s|)

def inverseWatsonProductCoefficient (A p : ℝ) : ℝ :=
  (1 + (2 * Real.pi) ^ 2) * inverseWatsonFourierCoefficient A p

lemma inverseWatsonFourierCoefficient_nonnegative {A p : ℝ} (hp : 0 < p) :
    0 ≤ inverseWatsonFourierCoefficient A p := by
  have hK := BesselTransform.realK_nonneg (2 * A + 2) (p / 2)
  have hi : 0 ≤ ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  unfold inverseWatsonFourierCoefficient
  positivity

lemma inverseWatsonProductCoefficient_nonnegative {A p : ℝ} (hp : 0 < p) :
    0 ≤ inverseWatsonProductCoefficient A p :=
  mul_nonneg (by positivity) (inverseWatsonFourierCoefficient_nonnegative hp)

theorem inverseWatson_fourier_uniform_bound (ν : ℂ) {A p : ℝ} (hp : 0 < p)
    (hν : |ν.re| ≤ A) (w : ℝ) :
    (1 + w ^ 2) * ‖𝓕 (inverseWatsonKernel ν p) w‖ ≤ inverseWatsonFourierCoefficient A p := by
  obtain ⟨h0, h1, h2⟩ := inverseWatson_jet_integrable ν hp
  have hE := integrable_exp_neg_abs (half_pos hp)
  have hI0 : (∫ s : ℝ, ‖inverseWatsonKernel ν p s‖) ≤
      watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by
    rw [← integral_const_mul]
    exact integral_mono h0.norm (hE.const_mul _) (fun s => (inverseWatson_jet_norm_bounds ν hp s).1)
  have hI2 : (∫ s : ℝ, ‖inverseWatsonSecond ν p s‖) ≤
      ((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p) *
        ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by
    rw [← integral_const_mul]
    exact integral_mono h2.norm (hE.const_mul _) (fun s => (inverseWatson_jet_norm_bounds ν hp s).2.2)
  have hν2 : |(2 * ν).re| ≤ 2 * A := by
    have h := mul_le_mul_of_nonneg_left hν (by norm_num : (0 : ℝ) ≤ 2)
    simpa [Complex.mul_re, abs_mul] using h
  have hB := watsonBoundConstant_order_cap (2 * ν) hp hν2
  have hInv : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
  have hJ : 0 ≤ ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  calc
    _ ≤ (∫ s : ℝ, ‖inverseWatsonKernel ν p s‖) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖inverseWatsonSecond ν p s‖ :=
      fourier_two_jet_bound h0 h1 h2 (hasDerivAt_inverseWatsonKernel ν hp)
        (hasDerivAt_inverseWatsonFirst ν hp) w
    _ ≤ (watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|)) +
        (4 * Real.pi ^ 2)⁻¹ * (((p ^ 2 + 4 * p + 4) * watsonBoundConstant (2 * ν) p) *
          ∫ s : ℝ, Real.exp (-(p / 2) * |s|)) :=
      add_le_add hI0 (mul_le_mul_of_nonneg_left hI2 hInv)
    _ = (1 + (4 * Real.pi ^ 2)⁻¹ * (p ^ 2 + 4 * p + 4)) *
        watsonBoundConstant (2 * ν) p * ∫ s : ℝ, Real.exp (-(p / 2) * |s|) := by ring
    _ ≤ _ := by
      unfold inverseWatsonFourierCoefficient
      gcongr

/-- One actual Cauchy majorant controls the inverse product uniformly on every bounded
real-order strip, independently of its imaginary part. -/
theorem inverseWatson_product_uniform_bound (ν : ℂ) {A p : ℝ} (hp : 0 < p)
    (hν : |ν.re| ≤ A) (d : ℝ) :
    ‖BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d)‖ ≤
      inverseWatsonProductCoefficient A p * (1 + d ^ 2)⁻¹ := by
  let w := -d / (2 * Real.pi)
  have hw : -2 * Real.pi * w = d := by unfold w; field_simp
  have hF : 𝓕 (inverseWatsonKernel ν p) w =
      BesselTransform.K ν (watsonLeftArgument p d) * BesselTransform.K ν (watsonRightArgument p d) := by
    rw [inverseWatsonKernel_fourier ν hp, hw]
  have hscale : 1 + d ^ 2 ≤ (1 + (2 * Real.pi) ^ 2) * (1 + w ^ 2) := by
    have hd : d = -(2 * Real.pi) * w := by nlinarith [hw]
    rw [hd]
    nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg w]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + d ^ 2)).mpr
  rw [← hF]
  calc
    _ ≤ ((1 + (2 * Real.pi) ^ 2) * (1 + w ^ 2)) * ‖𝓕 (inverseWatsonKernel ν p) w‖ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hscale (norm_nonneg (𝓕 (inverseWatsonKernel ν p) w))
    _ ≤ (1 + (2 * Real.pi) ^ 2) * inverseWatsonFourierCoefficient A p := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inverseWatson_fourier_uniform_bound ν hp hν w) (by positivity)
    _ = _ := rfl

end

end Erdos287.KuznetsovRadial
