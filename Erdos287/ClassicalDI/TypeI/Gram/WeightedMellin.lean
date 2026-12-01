import Erdos287.ClassicalDI.TypeI.Gram.Actual

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open MeasureTheory Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

theorem sourceDensityNorm_nonneg (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) :
    0 ≤ sourceDensityNorm f d R₀ H₀ τ a R H F A D C u :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem sourceDensityNorm_weighted_bound (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+)
    {w B : ℝ} (hw : 0 ≤ w)
    (hB : ∀ ζ : ℝ, w * cutoffClassSource f d R₀ H₀ ζ R H F A D C u ≤ B) :
    Real.sqrt w * sourceDensityNorm f d R₀ H₀ τ a R H F A D C u ≤
      (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ζ‖) * Real.sqrt B := by
  unfold sourceDensityNorm
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => by positivity)
    ((typeIFirstMellinDensity_integrable DICutoff.order τ a).norm.mul_const (Real.sqrt B))
  filter_upwards [] with ζ
  have hh := Real.sqrt_le_sqrt (hB ζ)
  rw [Real.sqrt_mul hw] at hh
  convert mul_le_mul_of_nonneg_left hh (norm_nonneg (typeIFirstMellinDensity DICutoff.order τ a ζ)) using 1 <;> ring

theorem sourceDensityNorm_weighted_sq (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+)
    {w B : ℝ} (hw : 0 ≤ w) (hB0 : 0 ≤ B)
    (hB : ∀ ζ : ℝ, w * cutoffClassSource f d R₀ H₀ ζ R H F A D C u ≤ B) :
    w * sourceDensityNorm f d R₀ H₀ τ a R H F A D C u ^ 2 ≤
      (∫ ζ : ℝ, ‖typeIFirstMellinDensity DICutoff.order τ a ζ‖) ^ 2 * B := by
  have hh := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (sourceDensityNorm_nonneg f d R₀ H₀ τ a R H F A D C u))
    (sourceDensityNorm_weighted_bound f d R₀ H₀ τ a R H F A D C u hw hB) 2
  simpa only [mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hB0] using hh

end

end Erdos287.ClassicalDI.TypeI.Gram
