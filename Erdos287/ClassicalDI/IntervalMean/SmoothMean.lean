import Erdos287.ClassicalDI.IntervalMean.SmoothRectangle
import Erdos287.ClassicalDI.IntervalMean.RectangleBudget

/-! The actual smooth Kloosterman rectangle initial mean, with a closed Fourier constant. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe

set_option backward.isDefEq.respectTransparency false

def rectangleFrequency (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  (((q : ℕ) : ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
    star (positiveTwistedRectangle q A B M N (-(t / 2)))

theorem rectangleFrequency_norm (q : ℕ+) (Y : ℝ) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    ‖rectangleFrequency q Y A B M N t‖ = ((q : ℕ) : ℝ)⁻¹ * ‖Tests.densityFourierDensity t‖ *
      ‖positiveTwistedRectangle q A B M N (-(t / 2))‖ := by
  simp only [rectangleFrequency, norm_mul, norm_inv, Complex.norm_natCast, unitPhase_norm, norm_star, mul_one]

theorem smooth_mean_integrand_integrable (Y : ℝ) (q : ℕ+) (A B : ℤ) (M N : ℕ) :
    Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ *
      ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
        ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)) := by
  have h := (smoothRectangle_fourier_integrable Y q A B M N).norm.const_mul
    (((q : ℕ).divisors.card : ℝ))
  apply h.congr
  apply Filter.Eventually.of_forall
  intro t
  have he := rectangleFrequency_norm q Y A B M N t
  change (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ = _
  rw [he]
  simp only [div_eq_mul_inv]
  ring

theorem smooth_rectangle_norm_integral {Y : ℝ} (hY : 0 < Y) (q : ℕ+) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) :
    (((q : ℕ).divisors.card : ℝ)) * ‖smoothRectangle q Y A B M N‖ ≤
      ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) := by
  rw [smoothRectangle_fourier hY q hA hB M N]
  calc
    _ ≤ (((q : ℕ).divisors.card : ℝ)) *
        (∫ t : ℝ, ‖rectangleFrequency q Y A B M N t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
    _ = ∫ t : ℝ, (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (((q : ℕ).divisors.card : ℝ)) * ‖rectangleFrequency q Y A B M N t‖ =
        ‖Tests.densityFourierDensity t‖ *
          ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
            ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)
      rw [rectangleFrequency_norm]
      simp only [div_eq_mul_inv]
      ring

theorem complete_smooth_rectangle_mean {Y : ℝ} (hY : 0 < Y) {K : ℕ} (hK : 0 < K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ positiveLevelRange K, (((q : ℕ).divisors.card : ℝ)) *
      ‖smoothRectangle q Y A B M N‖) ≤ (10 : ℝ) ^ (15 : ℕ) * rectangleBudget K M N := by
  have hI := integrable_finsetSum (positiveLevelRange K)
    (fun q _ => smooth_mean_integrand_integrable Y q A B M N)
  have hBudget := rectangleBudget_nonneg hK M N
  have hR : Integrable (fun t : ℝ => ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N) := by
    apply (Tests.densityFourierDensity_second_integrable.mul_const (rectangleBudget K M N)).congr
    apply Filter.Eventually.of_forall
    intro t
    ring
  calc
    _ ≤ ∑ q ∈ positiveLevelRange K, ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) :=
      sum_le_sum (fun q _ => smooth_rectangle_norm_integral hY q hA hB M N)
    _ = ∫ t : ℝ, ∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) :=
      (integral_finsetSum _ (fun q _ => smooth_mean_integrand_integrable Y q A B M N)).symm
    _ ≤ ∫ t : ℝ, ‖Tests.densityFourierDensity t‖ * (1 + |t|) ^ 2 * rectangleBudget K M N := by
      apply integral_mono hI hR
      intro t
      change (∑ q ∈ positiveLevelRange K, ‖Tests.densityFourierDensity t‖ *
        ((((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
          ‖positiveTwistedRectangle q A B M N (-(t / 2))‖)) ≤ _
      rw [← mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (complete_rectangle_frequency_bound hK hA hB M N t hM hN) (norm_nonneg (Tests.densityFourierDensity t))
      convert h using 1 <;> ring
    _ = rectangleBudget K M N * ∫ t : ℝ, (1 + |t|) ^ 2 * ‖Tests.densityFourierDensity t‖ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      ring
    _ ≤ rectangleBudget K M N * (10 : ℝ) ^ (15 : ℕ) :=
      mul_le_mul_of_nonneg_left Tests.densityFourierDensity_second_moment_le hBudget
    _ = _ := by ring

end
end Erdos287.ClassicalDI.IntervalMean
