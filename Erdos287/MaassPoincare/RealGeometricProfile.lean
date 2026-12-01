module

public import Erdos287.MaassPoincare.MixedGram
public import Erdos287.KuznetsovRadial.GeometricProfile

/-! Actual geometric DI normalization for every positive real modulus. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open MeasureTheory Set KuznetsovRadial PoincareBound
open scoped ComplexConjugate

lemma realGramKernel_sqrtProfile_explicit (n m : ℤ) (g h : ℝ → ℂ) (a b y t : ℝ) (q : ℝ) :
    realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t) =
      (Real.sqrt y * Real.sqrt (y / (q ^ 2 * (t ^ 2 + y ^ 2))) / y ^ 2 : ℝ) •
        (g (a * y) * conj (h (b * (y / (q ^ 2 * (t ^ 2 + y ^ 2))))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((((n : ℝ) * t + (m : ℝ) * t / (q ^ 2 * (t ^ 2 + y ^ 2))) : ℝ) : ℂ))) := by
  let D := q ^ 2 * (t ^ 2 + y ^ 2)
  change (1 / y ^ 2 : ℝ) •
    (sqrtProfile g a y * conj (sqrtProfile h b (y / D) * phase m (-t / D) * phase (-n) t)) = _
  rw [mul_assoc (sqrtProfile h b (y / D)), map_mul, conjugate_rational_phases n m D t]
  simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, D]
  push_cast
  ring

/-- Exact passage from the actual rational Gram integrand to logarithmic height and slope
coordinates, with its full physical Fourier phase. -/
lemma realGramKernel_logCoordinate (n m : ℤ) (g h : ℝ → ℂ) (a b s : ℝ) (q : ℝ)
    (hq : 0 < q) {y : ℝ} (hy : 0 < y) :
    y • realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, y * s) =
      (1 / (q * y * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (g (a * y) * conj (h (b / (q ^ 2 * y * (1 + s ^ 2)))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((s * ((n : ℝ) * y + (m : ℝ) / (q ^ 2 * y * (1 + s ^ 2))) : ℝ) : ℂ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have hv : b * (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      b / (q ^ 2 * y * (1 + s ^ 2)) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  have hphase : (n : ℝ) * (y * s) + (m : ℝ) * (y * s) / (q ^ 2 * ((y * s) ^ 2 + y ^ 2)) =
      s * ((n : ℝ) * y + (m : ℝ) / (q ^ 2 * y * (1 + s ^ 2))) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [realGramKernel_sqrtProfile_explicit, hv, hphase, smul_smul,
    sqrt_inverted_height_product hq0 hy]
  congr 1
  field_simp

/-- The actual geometric Gram kernel depends on the scaled Fourier frequencies through the
single argument `sqrt(ab)/q` and their two signed frequency ratios. -/
lemma realGramKernel_normalized (n m : ℤ) (g h : ℝ → ℂ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (q : ℝ) (hq : 0 < q) (s : ℝ) :
    a⁻¹ • ((r / a) • realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) =
      (1 / (q : ℝ) : ℝ) • geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) r s := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hx : (Real.sqrt (a * b) / q) ^ 2 = (a * b) / q ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hz : (Real.sqrt (a * b) / q) ^ 2 / (r * (1 + s ^ 2)) =
      b / (q ^ 2 * (r / a) * (1 + s ^ 2)) := by
    rw [hx]
    field_simp
  have hp : s * ((n : ℝ) * (r / a) + (m : ℝ) / (q ^ 2 * (r / a) * (1 + s ^ 2))) =
      s * (((n : ℝ) / a) * r + ((m : ℝ) / b) *
        ((Real.sqrt (a * b) / q) ^ 2 / (r * (1 + s ^ 2)))) := by
    rw [hz]
    field_simp
  rw [realGramKernel_logCoordinate n m g h a b s q hq (div_pos hr ha), smul_smul]
  unfold geometricProfileKernel
  rw [hz, hp, show a * (r / a) = r by field_simp]
  rw [hz, smul_smul]
  congr 1
  field_simp

/-- The actual off-diagonal Gram transform is the explicit frequency-normalized geometric
convolution. Both integrations are genuine Lebesgue integrals, and the exact prefactor is `1/q`. -/
theorem realModulusGram_sqrtProfile_eq_geometricProfile (n m : ℤ) (g h : ℝ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) (hq : 0 < q) :
    realModulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      (1 / (q : ℝ) : ℝ) • geometricProfile g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun y => ∫ t : ℝ, realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t))
    0 (inv_pos.mpr ha)
  have hheight : realModulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      a⁻¹ • ∫ r in Ioi (0 : ℝ), ∫ t : ℝ,
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
    simpa only [realModulusGram, mul_zero, mul_comm a⁻¹, ← div_eq_mul_inv, zero_div] using hscale.symm
  have hhorizontal (r : ℝ) (hr : 0 < r) :
      (∫ t : ℝ, realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) =
        (r / a) • ∫ s : ℝ,
          realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s) := by
    have hy : 0 < r / a := div_pos hr ha
    have hh := congrArg (fun z : ℂ => (r / a) • z) (Measure.integral_comp_mul_left
      (fun t => realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) (r / a))
    simp only [smul_smul, abs_of_pos (inv_pos.mpr hy), mul_inv_cancel₀ hy.ne', one_smul] at hh
    exact hh.symm
  calc
    _ = ∫ r in Ioi (0 : ℝ), a⁻¹ • ∫ t : ℝ,
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
      rw [hheight, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, a⁻¹ • ((r / a) •
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hhorizontal r hr, integral_smul, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, (1 / (q : ℝ) : ℝ) •
        geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b) (Real.sqrt (a * b) / q) r s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      apply integral_congr_ae
      filter_upwards [] with s
      exact realGramKernel_normalized n m g h ha hb hr q hq s
    _ = _ := by
      simp_rw [integral_smul]
      rfl

theorem realModulusGram_scaled_eq_diGeometricProfile (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (g h : ℝ → ℂ) (q : ℝ) (hq : 0 < q) :
    realModulusGram n m (sqrtProfile g (n.natAbs : ℝ)) (sqrtProfile h (m.natAbs : ℝ)) q =
      (1 / q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
        (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) := by
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hma : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  rw [realModulusGram_sqrtProfile_eq_geometricProfile n m g h hna hma q hq,
    signedFrequencyRatio, signedFrequencyRatio, diGeometricProfile]
  have harg : (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) /
      (4 * Real.pi) = Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q := by
    field_simp
  rw [harg]


end

end Erdos287.MaassPoincare
