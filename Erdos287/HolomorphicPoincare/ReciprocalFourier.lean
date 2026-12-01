module

public import Erdos287.HolomorphicPoincare.GammaProfile

/-! Fourier inversion gives the exact horizontal-line reciprocal-power integral. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

lemma reciprocalPower_nat_integrable {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) := by
  have hbase := (reciprocalPower_integrable (w := 1) (by decide) hy).norm.const_mul
    (y ^ (k - 2))⁻¹
  apply hbase.mono'
  · have hz (x : ℝ) : (horocyclePoint x y hy : ℂ) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      change y = 0 at hh
      exact hy.ne' hh
    exact ((continuous_coe.comp (horocyclePoint_continuous hy)).zpow₀
      (-(k : ℤ)) (fun x => Or.inl (hz x))).aestronglyMeasurable
  · filter_upwards [] with x
    simp only [zpow_neg, zpow_natCast, norm_inv, norm_pow]
    have hn := Complex.im_le_norm (horocyclePoint x y hy : ℂ)
    change y ≤ ‖(horocyclePoint x y hy : ℂ)‖ at hn
    have hpos : 0 < ‖(horocyclePoint x y hy : ℂ)‖ := hy.trans_le hn
    have hpow : ‖(horocyclePoint x y hy : ℂ)‖ ^ k =
        ‖(horocyclePoint x y hy : ℂ)‖ ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hlow : y ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2 ≤
        ‖(horocyclePoint x y hy : ℂ)‖ ^ k := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hn _) (sq_nonneg _)
    have hh := one_div_le_one_div_of_le (by positivity :
      0 < y ^ (k - 2) * ‖(horocyclePoint x y hy : ℂ)‖ ^ 2) hlow
    simpa only [one_div, mul_inv_rev, mul_comm, Nat.one_mul] using hh

lemma gammaProfile_fourier_integrable {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) :
    Integrable (𝓕 (gammaProfile j y)) := by
  have hi : Integrable (𝓕⁻ (gammaProfile j y)) := by
    change Integrable (fun x : ℝ => 𝓕⁻ (gammaProfile j y) x)
    simp_rw [gammaProfile_fourierInv j hy]
    exact (reciprocalPower_nat_integrable (by omega : 2 ≤ j + 1) hy).const_mul _
  have hh := hi.comp_neg
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hh

/-- Exact Fourier transform of every integrable reciprocal power on a positive horizontal line. -/
theorem integral_reciprocalPower_fourier {k : ℕ} (hk : 2 ≤ k) {y m : ℝ}
    (hy : 0 < y) (hm : 0 < m) :
    (∫ x : ℝ, Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
      (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) =
      ((-2 * Real.pi * Complex.I) ^ k / ((k - 1).factorial : ℂ)) *
        (m : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) := by
  let b : ℂ := -2 * Real.pi * Complex.I
  let C : ℂ := ((k - 1).factorial : ℂ) / b ^ k
  have hk₁ : k - 1 + 1 = k := by omega
  have hInv : 𝓕⁻ (gammaProfile (k - 1) y) = fun x : ℝ =>
      C * (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)) := by
    funext x
    simpa only [hk₁, b, C] using gammaProfile_fourierInv (k - 1) hy x
  have hh := (gammaProfile_integrable (k - 1) hy).fourier_fourierInv_eq
    (gammaProfile_fourier_integrable (by omega : 1 ≤ k - 1) hy)
    (gammaProfile_continuousAt (k - 1) y hm)
  rw [hInv, Real.fourier_real_eq_integral_exp_smul] at hh
  simp only [smul_eq_mul] at hh
  have he : (fun x : ℝ => Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
      (C * (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)))) = fun x : ℝ =>
        C * (Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
          (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ))) := by funext x; ring
  rw [he, integral_const_mul, gammaProfile, Set.indicator_of_mem (show m ∈ Set.Ioi (0 : ℝ) from hm), laplaceIntegrand] at hh
  have hb : b ≠ 0 := by
    dsimp only [b]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hf : ((k - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
  have hcancel : (b ^ k / ((k - 1).factorial : ℂ)) * C = 1 := by
    dsimp only [C]
    field_simp
  calc
    _ = (b ^ k / ((k - 1).factorial : ℂ)) * (C *
        (∫ x : ℝ, Complex.exp ((-2 * Real.pi * x * m : ℝ) * Complex.I) *
          (horocyclePoint x y hy : ℂ) ^ (-(k : ℤ)))) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [hh]; simp only [b, mul_assoc]

end

end Erdos287.HolomorphicPoincare
