module

public import Erdos287.MaassPoincare.ZeroMode.Euler
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set

lemma power_div_continuousOn (a : ℝ) :
    ContinuousOn (fun y : ℝ => power a y / (y : ℂ)) (Ici (1 : ℝ)) := by
  intro y hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  exact ((power_hasDerivAt a hypos).continuousAt.div
    Complex.ofRealCLM.continuous.continuousAt (Complex.ofReal_ne_zero.mpr hypos.ne')).continuousWithinAt

lemma norm_power_div_sq (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖power a y / (y : ℂ)‖ ^ 2 = y ^ (2 * a - 2) := by
  have hp : ‖power a y‖ = y ^ a := by
    simp only [power, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.rpow_pos_of_pos hy a)
  have hd : ‖power a y / (y : ℂ)‖ = y ^ a / y := by
    have hh := norm_div (power a y) (y : ℂ)
    simpa only [hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] using! hh
  rw [hd, div_pow]
  have hnum : (y ^ a) ^ 2 = y ^ (2 * a) := by
    rw [pow_two, ← Real.rpow_add hy]
    congr 1
    ring
  rw [hnum, Real.rpow_sub hy, Real.rpow_two]

/-- Exact weighted-tail integrability threshold of every actual Euler power. -/
lemma power_div_memLp_iff (a : ℝ) :
    MemLp (fun y : ℝ => power a y / (y : ℂ)) 2 (volume.restrict (Ici (1 : ℝ))) ↔ a < 1 / 2 := by
  rw [memLp_two_iff_integrable_sq_norm
    ((power_div_continuousOn a).aestronglyMeasurable measurableSet_Ici)]
  have he : (fun y : ℝ => ‖power a y / (y : ℂ)‖ ^ 2) =ᵐ[volume.restrict (Ici (1 : ℝ))]
      (fun y : ℝ => y ^ (2 * a - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact norm_power_div_sq a (lt_of_lt_of_le zero_lt_one hy)
  rw [integrable_congr he, ← restrict_Ioi_eq_restrict_Ici]
  change IntegrableOn (fun y : ℝ => y ^ (2 * a - 2)) (Ioi (1 : ℝ)) ↔ _
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- A square-integrable zero-mode Euler combination has no growing branch. The proof uses the true
`L²` tail space and the exact real-power integrability threshold. -/
lemma growing_coefficient_eq_zero {s : ℝ} (hs : 0 < s) (A B : ℂ)
    (hL2 : IntegrableOn (fun y : ℝ =>
      ‖(A * power (1 / 2 + s) y + B * power (1 / 2 - s) y) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) : A = 0 := by
  have hminus : MemLp (fun y : ℝ => power (1 / 2 - s) y / (y : ℂ)) 2
      (volume.restrict (Ici (1 : ℝ))) := (power_div_memLp_iff _).mpr (by linarith)
  have hcomb : MemLp (fun y : ℝ =>
      A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ)))
      2 (volume.restrict (Ici (1 : ℝ))) := by
    have hc : ContinuousOn (fun y : ℝ =>
        A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ))) (Ici (1 : ℝ)) :=
      (continuousOn_const.mul (power_div_continuousOn _)).add
        (continuousOn_const.mul (power_div_continuousOn _))
    apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ici)).mpr
    apply hL2.congr
    filter_upwards [] with y
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    ring
  have hA : MemLp (fun y : ℝ => A * (power (1 / 2 + s) y / (y : ℂ))) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    apply (hcomb.sub (hminus.const_mul B)).ae_eq
    filter_upwards [] with y
    change A * (power (1 / 2 + s) y / (y : ℂ)) + B * (power (1 / 2 - s) y / (y : ℂ)) -
      B * (power (1 / 2 - s) y / (y : ℂ)) = _
    ring
  by_contra hne
  have hplus : MemLp (fun y : ℝ => power (1 / 2 + s) y / (y : ℂ)) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    apply (hA.const_mul A⁻¹).ae_eq
    filter_upwards [] with y
    change A⁻¹ * (A * (power (1 / 2 + s) y / (y : ℂ))) = _
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have he := (power_div_memLp_iff _).mp hplus
  linarith

end Erdos287.MaassPoincare.ZeroMode
