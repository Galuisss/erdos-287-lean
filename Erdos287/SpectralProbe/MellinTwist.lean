import Erdos287.SpectralProbe.ExceptionalRealMean

/-! Actual Mellin twists of the Fourier columns in the two modulus exchanges. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

/-- The actual frequency twist `a_n |n|^(it)` on the nonzero Fourier modes. -/
def spectralTwist (a : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  a n * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n.natAbs : ℝ) : ℂ))

lemma spectralTwist_norm (a : ℤ → ℂ) (t : ℝ) (n : ℤ) : ‖spectralTwist a t n‖ = ‖a n‖ := by
  rw [spectralTwist, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_sub, one_mul, neg_zero,
    Real.exp_zero, mul_one]

lemma spectralTwist_add (a : ℤ → ℂ) (s t : ℝ) : spectralTwist (spectralTwist a s) t = spectralTwist a (s + t) := by
  funext n
  simp only [spectralTwist, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma spectralTwist_mass (I : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    (∑ n ∈ I, ‖spectralTwist a t n‖ ^ 2) = ∑ n ∈ I, ‖a n‖ ^ 2 := by simp only [spectralTwist_norm]

theorem exceptionalRealMean_twist_fixed_bound {L : ℝ} (hL : 0 < L) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    exceptionalRealMean L U Y I (spectralTwist a t) hn0 ≤
      200000000 * (L + P) * (max 1 (Y * P / L)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  simpa only [spectralTwist_norm] using exceptionalRealMean_fixed_bound hL U hU I (spectralTwist a t) hP hY hn0 hnP

end
end Erdos287.SpectralProbe
