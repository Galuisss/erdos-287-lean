module

public import Erdos287.HolomorphicPoincare.Laplace
public import Erdos287.HolomorphicPoincare.ReciprocalPower
public import Mathlib.Analysis.Fourier.Inversion

/-! The genuine positive half-line Gamma profile and its reciprocal-power inverse Fourier transform. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

def gammaProfile (j : ℕ) (y : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (laplaceIntegrand j (2 * Real.pi * y : ℝ))

lemma gammaProfile_integrable (j : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (gammaProfile j y) := by
  rw [gammaProfile, integrable_indicator_iff measurableSet_Ioi]
  exact laplaceIntegrand_integrable j (by simp only [Complex.ofReal_re]; positivity)

lemma gammaProfile_continuousAt (j : ℕ) (y : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousAt (gammaProfile j y) m := by
  have hc : Continuous (laplaceIntegrand j (2 * Real.pi * y : ℝ)) := by
    unfold laplaceIntegrand
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hm] with t ht
  exact Set.indicator_of_mem ht _

/-- Exact inverse Fourier transform at every real point, obtained from the complex Gamma integral. -/
theorem gammaProfile_fourierInv (j : ℕ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (gammaProfile j y) x =
      ((j.factorial : ℂ) / (-2 * Real.pi * Complex.I) ^ (j + 1)) *
        (horocyclePoint x y hy : ℂ) ^ (-((j + 1 : ℕ) : ℤ)) := by
  let s : ℂ := (2 * Real.pi : ℂ) * ((y : ℂ) - Complex.I * x)
  have hs : 0 < s.re := by
    dsimp only [s]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos]
  rw [Real.fourierInv_eq']
  have he (t : ℝ) : Complex.exp ((2 * Real.pi * inner ℝ t x : ℝ) * Complex.I) •
      gammaProfile j y t = (Ioi (0 : ℝ)).indicator (laplaceIntegrand j s) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [gammaProfile, Set.indicator_of_mem ht, smul_eq_mul, laplaceIntegrand]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp only [s]
      simp only [real_inner_comm, inner_self_eq_norm_sq_to_K]
      change (2 * Real.pi * (t * x) : ℝ) * Complex.I + -((2 * Real.pi * y : ℝ) : ℂ) * t = _
      push_cast
      ring
    · simp only [gammaProfile, Set.indicator_of_notMem ht, smul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_indicator measurableSet_Ioi,
    integral_laplaceIntegrand j hs]
  have hS : s = (-2 * Real.pi * Complex.I) * (horocyclePoint x y hy : ℂ) := by
    dsimp only [s]
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hS, mul_pow, zpow_neg, zpow_natCast]
  ring

end

end Erdos287.HolomorphicPoincare
