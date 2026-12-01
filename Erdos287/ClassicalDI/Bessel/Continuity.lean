import Erdos287.ClassicalDI.Bessel.GenericSameSign
import Erdos287.BesselSeries.GlobalKernelContinuity
import Erdos287.BesselTransform.ExceptionalContinuity

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open MeasureTheory Set Filter Erdos287.BesselTransform
open scoped Topology

lemma continuous_sameSignKernel_exceptional {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (1 / 4) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero hx hx'
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_exceptional_pos hrpos r.property.2).ne') Complex.I_ne_zero
    exact (Erdos287.BesselTransform.continuousAt_sameSignKernel_nonzero_pos hx
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hs).comp
        (f := fun s : Icc (0 : ℝ) (1 / 4) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

theorem continuous_sameSignTransform_exceptional {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (1 / 2 : ℝ)
  have hbase : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    have hh := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    positivity
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using aestronglyMeasurable_sameSignKernel_zero g
    · exact (integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · simp only [hr, Complex.ofReal_zero, zero_mul]
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1
          (t := 0) (by norm_num)
        norm_num only [abs_zero, add_zero, one_pow, div_one, Complex.ofReal_zero] at hh
        exact hh.trans (le_mul_of_one_le_right hbase (Real.one_le_rpow hY (by norm_num)))
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hpos r.property.2
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY (by linarith [r.property.2])) hbase)
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuous_const
    · exact (continuous_sameSignKernel_exceptional (Real.exp_pos u) (g.window u hu).2.2).mul continuous_const


end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel

lemma exceptional_cos_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/4) :
    1/2 ≤ Real.cos (Real.pi*r) := by
  have hp : 0 ≤ Real.pi*r := mul_nonneg Real.pi_pos.le hr
  have hu : Real.pi*r ≤ 1 := by nlinarith [Real.pi_le_four]
  have hs : (Real.pi*r)^2 ≤ 1 := by nlinarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=Real.pi*r)]

end Erdos287.ClassicalDI.Bessel
