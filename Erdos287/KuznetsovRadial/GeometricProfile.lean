module

public import Erdos287.MaassPoincare.Gram
public import Erdos287.PoincareBound.Vertical
public import Erdos287.SpectralProbe.ComplexPairing

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Erdos287.KuznetsovRadial

open MaassPoincare PoincareBound

/-- The exact rational-phase convolution kernel of two physical logarithmic probes. -/
def geometricProfileKernel (g h : ℝ → ℂ) (α β x : ℝ) (r s : ℝ) : ℂ :=
  (1 / (r * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (g r * conj (h (x ^ 2 / (r * (1 + s ^ 2)))) *
      Complex.exp ((2 * Real.pi * Complex.I) *
        ((s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) : ℂ)))

/-- The actual geometric convolution profile; at modulus `q` its argument is `sqrt(|nm|)/q`. -/
def geometricProfile (g h : ℝ → ℂ) (α β x : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, geometricProfileKernel g h α β x r s

lemma conjugate_rational_phases (n m : ℤ) (D t : ℝ) :
    conj (phase m (-t / D) * phase (-n) t) =
      Complex.exp ((2 * Real.pi * Complex.I) * ((((n : ℝ) * t + (m : ℝ) * t / D) : ℝ) : ℂ)) := by
  rw [map_mul, phase_conj, phase_conj]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gramKernel_sqrtProfile_explicit (n m : ℤ) (g h : ℝ → ℂ) (a b y t : ℝ) (q : ℕ) :
    gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t) =
      (Real.sqrt y * Real.sqrt (y / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))) / y ^ 2 : ℝ) •
        (g (a * y) * conj (h (b * (y / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((((n : ℝ) * t + (m : ℝ) * t / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))) : ℝ) : ℂ))) := by
  let D := (q : ℝ) ^ 2 * (t ^ 2 + y ^ 2)
  change (1 / y ^ 2 : ℝ) •
    (sqrtProfile g a y * conj (sqrtProfile h b (y / D) * phase m (-t / D) * phase (-n) t)) = _
  rw [mul_assoc (sqrtProfile h b (y / D)), map_mul, conjugate_rational_phases n m D t]
  simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, D]
  push_cast
  ring

lemma sqrt_inverted_height_product {q y s : ℝ} (hq : 0 < q) (hy : 0 < y) :
    Real.sqrt y * Real.sqrt (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      1 / (q * Real.sqrt (1 + s ^ 2)) := by
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have he : y * (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) = 1 / (q ^ 2 * (1 + s ^ 2)) := by
    field_simp [hq.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [← Real.sqrt_mul hy.le, he, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_pos hq]

/-- Exact passage from the actual rational Gram integrand to logarithmic height and slope
coordinates, with its full physical Fourier phase. -/
lemma gramKernel_logCoordinate (n m : ℤ) (g h : ℝ → ℂ) (a b s : ℝ) (q : ℕ)
    (hq : 0 < q) {y : ℝ} (hy : 0 < y) :
    y • gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, y * s) =
      (1 / ((q : ℝ) * y * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (g (a * y) * conj (h (b / ((q : ℝ) ^ 2 * y * (1 + s ^ 2)))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((s * ((n : ℝ) * y + (m : ℝ) / ((q : ℝ) ^ 2 * y * (1 + s ^ 2))) : ℝ) : ℂ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have hv : b * (y / ((q : ℝ) ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      b / ((q : ℝ) ^ 2 * y * (1 + s ^ 2)) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  have hphase : (n : ℝ) * (y * s) + (m : ℝ) * (y * s) / ((q : ℝ) ^ 2 * ((y * s) ^ 2 + y ^ 2)) =
      s * ((n : ℝ) * y + (m : ℝ) / ((q : ℝ) ^ 2 * y * (1 + s ^ 2))) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [gramKernel_sqrtProfile_explicit, hv, hphase, smul_smul,
    sqrt_inverted_height_product hq0 hy]
  congr 1
  field_simp

/-- The actual geometric Gram kernel depends on the scaled Fourier frequencies through the
single argument `sqrt(ab)/q` and their two signed frequency ratios. -/
lemma gramKernel_normalized (n m : ℤ) (g h : ℝ → ℂ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (q : ℕ) (hq : 0 < q) (s : ℝ) :
    a⁻¹ • ((r / a) • gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) =
      (1 / (q : ℝ) : ℝ) • geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) r s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hx : (Real.sqrt (a * b) / (q : ℝ)) ^ 2 = (a * b) / (q : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hz : (Real.sqrt (a * b) / (q : ℝ)) ^ 2 / (r * (1 + s ^ 2)) =
      b / ((q : ℝ) ^ 2 * (r / a) * (1 + s ^ 2)) := by
    rw [hx]
    field_simp
  have hp : s * ((n : ℝ) * (r / a) + (m : ℝ) / ((q : ℝ) ^ 2 * (r / a) * (1 + s ^ 2))) =
      s * (((n : ℝ) / a) * r + ((m : ℝ) / b) *
        ((Real.sqrt (a * b) / (q : ℝ)) ^ 2 / (r * (1 + s ^ 2)))) := by
    rw [hz]
    field_simp
  rw [gramKernel_logCoordinate n m g h a b s q hq (div_pos hr ha), smul_smul]
  unfold geometricProfileKernel
  rw [hz, hp, show a * (r / a) = r by field_simp]
  rw [hz, smul_smul]
  congr 1
  field_simp

/-- The actual off-diagonal Gram transform is the explicit frequency-normalized geometric
convolution. Both integrations are genuine Lebesgue integrals, and the exact prefactor is `1/q`. -/
theorem modulusGram_sqrtProfile_eq_geometricProfile (n m : ℤ) (g h : ℝ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) (hq : 0 < q) :
    modulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      (1 / (q : ℝ) : ℝ) • geometricProfile g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun y => ∫ t : ℝ, gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t))
    0 (inv_pos.mpr ha)
  have hheight : modulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      a⁻¹ • ∫ r in Ioi (0 : ℝ), ∫ t : ℝ,
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
    simpa only [modulusGram, mul_zero, mul_comm a⁻¹, ← div_eq_mul_inv, zero_div] using hscale.symm
  have hhorizontal (r : ℝ) (hr : 0 < r) :
      (∫ t : ℝ, gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) =
        (r / a) • ∫ s : ℝ,
          gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s) := by
    have hy : 0 < r / a := div_pos hr ha
    have hh := congrArg (fun z : ℂ => (r / a) • z) (Measure.integral_comp_mul_left
      (fun t => gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) (r / a))
    simp only [smul_smul, abs_of_pos (inv_pos.mpr hy), mul_inv_cancel₀ hy.ne', one_smul] at hh
    exact hh.symm
  calc
    _ = ∫ r in Ioi (0 : ℝ), a⁻¹ • ∫ t : ℝ,
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
      rw [hheight, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, a⁻¹ • ((r / a) •
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) := by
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
      exact gramKernel_normalized n m g h ha hb hr q hq s
    _ = _ := by
      simp_rw [integral_smul]
      rfl

/-- The same concrete geometric convolution in the standard DI physical argument `4πsqrt(|nm|)/q`. -/
def diGeometricProfile (g h : ℝ → ℂ) (α β x : ℝ) : ℂ :=
  geometricProfile g h α β (x / (4 * Real.pi))

lemma signedFrequencyRatio (n : ℤ) : (n : ℝ) / (n.natAbs : ℝ) = (n.sign : ℝ) := by
  by_cases hn : n = 0
  · simp only [hn, Int.natAbs_zero, Nat.cast_zero, zero_div, Int.sign_zero, Int.cast_zero]
  · have habs : (n.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hn
    apply (div_eq_iff habs).mpr
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_natAbs n).symm
    simpa only [Int.cast_mul, Int.cast_natCast] using hh

/-- The complete actual geometric Gram transform of the project's scaled probes, with both
frequency signs and the exact standard DI modulus argument. -/
theorem modulusGram_scaled_eq_diGeometricProfile (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (g h : ℝ → ℂ) (q : ℕ) (hq : 0 < q) :
    modulusGram n m (sqrtProfile g (n.natAbs : ℝ)) (sqrtProfile h (m.natAbs : ℝ)) q =
      (1 / (q : ℝ) : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
        (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) := by
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hma : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  rw [modulusGram_sqrtProfile_eq_geometricProfile n m g h hna hma q hq,
    signedFrequencyRatio, signedFrequencyRatio, diGeometricProfile]
  have harg : (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / (q : ℝ)) /
      (4 * Real.pi) = Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / (q : ℝ) := by
    field_simp
  rw [harg]

/-- The true diagonal Gram form is the common logarithmic probe pairing, independently of the
positive physical Fourier scale. -/
lemma diagonalGram_sqrtProfile (g h : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    diagonalGram (sqrtProfile g a) (sqrtProfile h a) =
      ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r)) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • (g (a * y) * conj (h (a * y))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      calc
        _ = (Real.sqrt y ^ 2 / y ^ 2 : ℝ) • (g (a * y) * conj (h (a * y))) := by
          simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
          ring
        _ = _ := by
          rw [Real.sq_sqrt (le_of_lt hy)]
          congr 1
          field_simp
    _ = _ := SpectralProbe.complex_logIntegral_dilate (fun r => g r * conj (h r)) ha

end Erdos287.KuznetsovRadial
