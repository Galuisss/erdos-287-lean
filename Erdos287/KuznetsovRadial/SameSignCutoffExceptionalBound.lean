import Erdos287.KuznetsovRadial.SameSignCutoffKScalar
import Erdos287.KuznetsovRadial.SameSignKOrderMass

/-! A genuine inverse-eigenvalue majorant for every truncated source on the full exceptional spectrum. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma integrable_realK_order {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (SpectralKernel.K β) (Ioi 0) := by
  have hν : |(β : ℂ).re| < 1 := by simpa only [Complex.ofReal_re, abs_of_nonneg hβ0] using hβ
  have hi := integrable_nativeK_order hν
  change IntegrableOn (fun p : ℝ => BesselTransform.K (β : ℂ) p) (Ioi 0) at hi
  simp only [BesselTransform.K_ofReal] at hi
  exact_mod_cast hi.re

lemma integral_realK_order {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    (∫ p : ℝ in Ioi 0, SpectralKernel.K β p) = Real.pi / (2 * Real.cos (Real.pi * β / 2)) := by
  have hν : |(β : ℂ).re| < 1 := by simpa only [Complex.ofReal_re, abs_of_nonneg hβ0] using hβ
  have hh := integral_nativeK_order hν
  simp only [BesselTransform.K_ofReal] at hh
  rw [integral_complex_ofReal] at hh
  have hc : Complex.cos ((Real.pi : ℂ) * (β : ℂ) / 2) = (Real.cos (Real.pi * β / 2) : ℂ) := by
    rw [show (Real.pi : ℂ) * (β : ℂ) / 2 = (((Real.pi * β / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_cos]
  have he : (Real.pi : ℂ) / (2 * (Real.cos (Real.pi * β / 2) : ℂ)) =
      ((Real.pi / (2 * Real.cos (Real.pi * β / 2)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, he] at hh
  exact_mod_cast hh

lemma cos_pi_exceptional_lower {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    2 * (1 / 4 - r ^ 2) ≤ Real.cos (Real.pi * r) := by
  have hs := Real.mul_le_sin
    (show 0 ≤ Real.pi / 2 - Real.pi * r by nlinarith [Real.pi_pos])
    (show Real.pi / 2 - Real.pi * r ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
  rw [Real.sin_pi_div_two_sub] at hs
  have he : (2 / Real.pi) * (Real.pi / 2 - Real.pi * r) = 1 - 2 * r := by field_simp
  rw [he] at hs
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- The actual exceptional source K cutoff is dominated by one inverse-eigenvalue weight. -/
theorem norm_cutoffVolterraKTransform_exceptional_pole {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    ‖cutoffVolterraKTransform g hY R (((2 * r : ℝ) : ℂ))‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi) /
        (4 * (1 / 4 - r ^ 2)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hβ : 2 * r < 1 := by linarith
  have hi := (integrable_realK_order (by positivity : 0 ≤ 2 * r) hβ).const_mul C
  have hEig : 0 < 1 / 4 - r ^ 2 := by nlinarith [sq_nonneg r]
  have hm : (∫ p : ℝ in Ioi 0, SpectralKernel.K (2 * r) p) =
      Real.pi / (2 * Real.cos (Real.pi * r)) := by
    rw [integral_realK_order (by positivity : 0 ≤ 2 * r) hβ,
      show Real.pi * (2 * r) / 2 = Real.pi * r by ring]
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, C * SpectralKernel.K (2 * r) p := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      rw [cutoffVolterraKIntegrand_eq, sameSignVolterraSource_eq_mul_quotient,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'), norm_mul, norm_mul,
        BesselTransform.K_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (SpectralKernel.K_pos (2 * r) hp)]
      have hQ := SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) p
      have hχ := norm_physicalLogCutoff_le_one R p
      exact (mul_le_mul hχ (mul_le_mul_of_nonneg_right hQ (SpectralKernel.K_pos _ hp).le)
        (mul_nonneg (norm_nonneg _) (SpectralKernel.K_pos _ hp).le) zero_le_one).trans_eq (one_mul _)
    _ = C * Real.pi / (2 * Real.cos (Real.pi * r)) := by rw [integral_const_mul, hm]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (mul_nonneg hC Real.pi_pos.le) (by positivity)
      nlinarith [cos_pi_exceptional_lower hr hr']

end

end Erdos287.KuznetsovRadial
