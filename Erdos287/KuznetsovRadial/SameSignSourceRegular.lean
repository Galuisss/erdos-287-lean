import Erdos287.KuznetsovRadial.SameSignSourceTransform
import Erdos287.KuznetsovRadial.SameSignCosineFourier

/-! Exact inverse-source K normalization on the whole real DI line, including the removable zero. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma complexOrderSource_imag_eq_neg_nativeDI {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (t : ℝ) :
    complexOrderSource g (2 * Complex.I * (t : ℂ)) = -sameSignTransform g.physical (t : ℂ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hb : |(2 * Complex.I * (t : ℂ)).re| ≤ 1 := by norm_num [Complex.mul_re, Complex.mul_im]
  have hfreq : Real.pi * (t / Real.pi) = t := by field_simp
  have hf := cosineHeatProfile_fourier g hY (t / Real.pi)
  rw [cosineHeatProfile_fourier_cosine g hYp, hfreq] at hf
  have hs : complexOrderSource g (2 * Complex.I * (t : ℂ)) = 2 * realOrderCosineAverage g t := by
    rw [complexOrderSource_eq_cosh g hYp hb, realOrderCosineAverage]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ici
    intro u _
    dsimp only
    congr 1
    rw [show (2 * Complex.I * (t : ℂ)) * (u : ℂ) = (((2 * t * u : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I]
  exact hs.trans hf

/-- The exact native scalar K/DI bridge holds at every real spectral frequency. -/
theorem sameSignVolterraKTransform_eq_regular {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (t : ℝ) :
    sameSignVolterraKTransform g (lt_of_lt_of_le zero_lt_one hY) (2 * Complex.I * (t : ℂ)) =
      -sameSignTransform g.physical (t : ℂ) / (2 * (Real.cosh (Real.pi * t) : ℂ)) := by
  have hb : |(2 * Complex.I * (t : ℂ)).re| < 1 := by
    norm_num [Complex.mul_re, Complex.mul_im]
  rw [sameSignVolterraKTransform_eq_orderSource g _ hb,
    complexOrderSource_imag_eq_neg_nativeDI g hY t,
    show (Real.pi : ℂ) * (2 * Complex.I * (t : ℂ)) / 2 =
      (((Real.pi * t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, ← Complex.ofReal_cosh]
  ring

end

end Erdos287.KuznetsovRadial
