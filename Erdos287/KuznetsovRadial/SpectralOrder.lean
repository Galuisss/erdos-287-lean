import Erdos287.SpectralKernel.ComplexDecay
import Erdos287.BesselConnection.DerivativeOrderAnalytic

noncomputable section

open Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

/-- The continuous real/imaginary Bessel order for the true real Laplacian parameter. -/
def spectralOrder (r : ℝ) : ℂ :=
  (Real.sqrt (1 / 4 - r) : ℂ) + (Real.sqrt (r - 1 / 4) : ℂ) * Complex.I

lemma spectralOrder_continuous : Continuous spectralOrder := by
  unfold spectralOrder
  fun_prop

lemma spectralOrder_of_le {r : ℝ} (hr : r ≤ 1 / 4) :
    spectralOrder r = (Real.sqrt (1 / 4 - r) : ℂ) := by
  simp only [spectralOrder, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr), Complex.ofReal_zero,
    zero_mul, add_zero]

lemma spectralOrder_of_ge {r : ℝ} (hr : 1 / 4 ≤ r) :
    spectralOrder r = (Real.sqrt (r - 1 / 4) : ℂ) * Complex.I := by
  simp only [spectralOrder, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr), Complex.ofReal_zero,
    zero_add]

lemma spectralOrder_sq (r : ℝ) : spectralOrder r ^ 2 = ((1 / 4 - r : ℝ) : ℂ) := by
  rcases le_total r (1 / 4) with hr | hr
  · rw [spectralOrder_of_le hr, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hr)]
  · rw [spectralOrder_of_ge hr, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr hr)]
    push_cast
    ring

lemma spectralOrder_conj (r : ℝ) :
    conj (spectralOrder r) = spectralOrder r ∨ conj (spectralOrder r) = -spectralOrder r := by
  rcases le_total r (1 / 4) with hr | hr
  · left
    rw [spectralOrder_of_le hr, Complex.conj_ofReal]
  · right
    rw [spectralOrder_of_ge hr, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

lemma K_spectralOrder_real (r x : ℝ) :
    ((BesselTransform.K (spectralOrder r) x).re : ℂ) = BesselTransform.K (spectralOrder r) x := by
  have he : conj (BesselTransform.K (spectralOrder r) x) = BesselTransform.K (spectralOrder r) x := by
    rw [← BesselConnection.K_conj]
    rcases spectralOrder_conj r with h | h
    · rw [h]
    · rw [h, BesselConnection.K_neg_order]
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    change 0 = (BesselTransform.K (spectralOrder r) x).im
    linarith

lemma KFirst_spectralOrder_real (r x : ℝ) :
    ((BesselConnection.firstDerivative (spectralOrder r) x).re : ℂ) =
      BesselConnection.firstDerivative (spectralOrder r) x := by
  have he : conj (BesselConnection.firstDerivative (spectralOrder r) x) =
      BesselConnection.firstDerivative (spectralOrder r) x := by
    rw [← BesselConnection.firstDerivative_conj]
    rcases spectralOrder_conj r with h | h
    · rw [h]
    · rw [h, BesselConnection.firstDerivative_neg_order]
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    change 0 = (BesselConnection.firstDerivative (spectralOrder r) x).im
    linarith

end Erdos287.KuznetsovRadial
