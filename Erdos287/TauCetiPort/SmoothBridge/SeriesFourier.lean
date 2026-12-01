module

public import Erdos287.MaassPoincare.HeightPairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Erdos287.TauCetiPort.SmoothBridge

open MeasureTheory Set MaassPoincare

noncomputable section

lemma phase_norm (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Absolute summability of the coefficients gives absolute summability at every real point. -/
theorem summable_phase_series {c : ℤ → ℂ} (hc : Summable (fun n => ‖c n‖)) (x : ℝ) :
    Summable (fun n => c n * phase n x) := by
  apply Summable.of_norm
  simpa only [norm_mul, phase_norm, mul_one] using hc

/-- Absolute summability alone justifies Fourier extraction through the genuine interval integral. -/
theorem integral_phase_series_mul {c : ℤ → ℂ} (hc : Summable (fun n => ‖c n‖)) (m : ℤ) :
    (∫ x in (0 : ℝ)..1, (∑' n : ℤ, c n * phase n x) * phase (-m) x) = c m := by
  let f : ℤ → ℝ → ℂ := fun n x => c n * phase n x * phase (-m) x
  have hnorm (n : ℤ) (x : ℝ) : ‖f n x‖ = ‖c n‖ := by
    simp only [f, norm_mul, phase_norm, mul_one]
  have hsum (x : ℝ) : Summable (fun n => f n x) := by
    apply Summable.of_norm
    simpa only [hnorm] using hc
  have hi : HasSum (fun n => ∫ x in (0 : ℝ)..1, f n x)
      (∫ x in (0 : ℝ)..1, ∑' n : ℤ, f n x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n (_ : ℝ) => ‖c n‖)
    · intro n
      exact ((continuous_const.mul (phase_continuous n)).mul
        (phase_continuous (-m))).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall (fun x _ => (hnorm n x).le)
    · exact Filter.Eventually.of_forall (fun _ _ => hc)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun x _ => (hsum x).hasSum)
  have hterm (n : ℤ) : (∫ x in (0 : ℝ)..1, f n x) = if n = m then c n else 0 := by
    have he : f n = fun x => c n * phase (n + -m) x := by
      funext x
      change c n * phase n x * phase (-m) x = c n * phase (n + -m) x
      rw [mul_assoc, phase_mul]
    rw [he, intervalIntegral.integral_const_mul, integral_phase]
    by_cases hnm : n = m
    · simp [hnm]
    · have hn : n + -m ≠ 0 := by omega
      simp [hnm, hn]
  have he := hi.tsum_eq
  simp only [hterm, tsum_ite_eq] at he
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑' n : ℤ, f n x := by
      apply intervalIntegral.integral_congr
      intro x _
      exact (tsum_mul_right (f := fun n : ℤ => c n * phase n x) (a := phase (-m) x)).symm
    _ = c m := he.symm

/-- A Fourier series with arbitrary height-dependent coefficients is exactly integer-periodic. -/
theorem periodic_of_eq_phase_series {F : UpperHalfPlane → ℂ} (c : ℤ → ℝ → ℂ)
    (hF : ∀ z, F z = ∑' n : ℤ, c n z.im * phase n z.re) :
    ∀ (k : ℤ) z, F ((k : ℝ) +ᵥ z) = F z := by
  intro k z
  rw [hF, hF]
  simp only [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  apply tsum_congr
  intro n
  rw [add_comm (k : ℝ) z.re, phase_add_int]

/-- Extraction at one height needs only the series identity on that horocycle. -/
theorem heightFourierCoefficient_eq_of_horocycle_phase_series {F : UpperHalfPlane → ℂ}
    {y : ℝ} (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (hF : ∀ x : ℝ, F (UpperHalfPlane.ofComplex ⟨x, y⟩) = ∑' n : ℤ, c n * phase n x)
    (m : ℤ) : heightFourierCoefficient F m y = c m := by
  unfold heightFourierCoefficient
  simp_rw [hF]
  exact integral_phase_series_mul hc m

/-- A pointwise upper-half-plane series representation gives the exact genuine height Fourier
coefficient at every positive height where its coefficient norms are summable. -/
theorem heightFourierCoefficient_eq_of_phase_series {F : UpperHalfPlane → ℂ}
    (c : ℤ → ℝ → ℂ) (hF : ∀ z, F z = ∑' n : ℤ, c n z.im * phase n z.re)
    {y : ℝ} (hy : 0 < y) (hc : Summable (fun n => ‖c n y‖)) (m : ℤ) :
    heightFourierCoefficient F m y = c m y := by
  apply heightFourierCoefficient_eq_of_horocycle_phase_series (fun n => c n y) hc
  intro x
  rw [hF, UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  rfl

end

end Erdos287.TauCetiPort.SmoothBridge
