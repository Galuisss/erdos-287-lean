import Erdos287.BesselTransform.KBasic
import Erdos287.BesselTransform.Exceptional
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Elementary uniform small-argument upper bounds for the actual positive K integral. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

lemma integrable_exp_tail {c : ℝ} (hc : 0 < c) (L : ℝ) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-c * (v - L))) (Ici L) := by
  have he : (fun v : ℝ ↦ Real.exp (-c * (v - L))) =
      (fun v : ℝ ↦ Real.exp (c * L) * Real.exp (-c * v)) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (show -c < 0 by linarith) L).const_mul _

lemma integral_exp_tail {c : ℝ} (hc : 0 < c) (L : ℝ) :
    (∫ v in Ici L, Real.exp (-c * (v - L))) = 1 / c := by
  have he : (fun v : ℝ ↦ Real.exp (-c * (v - L))) =
      (fun v : ℝ ↦ Real.exp (c * L) * Real.exp (-c * v)) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (show -c < 0 by linarith) L]
  rw [show -c * L = -(c * L) by ring, Real.exp_neg]
  field_simp

/-- A logarithmic bound uniform down to order zero, proved directly from the genuine K integral. -/
theorem realK_small_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    SpectralKernel.K r x ≤ (Real.log (2 / x) + 2) * (2 / x) ^ r := by
  let L := Real.log (2 / x)
  let P := Real.exp (r * L)
  let c := 1 - r
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hP : 0 < P := Real.exp_pos _
  have hc : 0 < c := by dsimp [c]; linarith
  have hfull := SpectralKernel.integrable_integrand r hx
  have htail := hfull.mono_set (Ici_subset_Ici.mpr hL)
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hfull htail
  have hfinite : (∫ v in (0 : ℝ)..L, SpectralKernel.integrand r x v) ≤ P * L := by
    calc
      _ ≤ ∫ _v in (0 : ℝ)..L, P := by
        apply intervalIntegral.integral_mono_on hL ((SpectralKernel.continuous_integrand r x).intervalIntegrable _ _)
          intervalIntegrable_const
        intro v hv
        have hv0 : 0 ≤ v := hv.1
        have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
        have hp : Real.exp (-x * Real.cosh v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v])
        have ho : Real.exp (r * v) ≤ P := Real.exp_le_exp.mpr (by nlinarith [hv.2])
        simpa only [SpectralKernel.integrand, one_mul] using
          mul_le_mul hp (hcosh.trans ho) (Real.cosh_pos _).le (by positivity)
      _ = P * L := by simp; ring
  have hpoint : ∀ v ∈ Ici L, SpectralKernel.integrand r x v ≤ P * Real.exp (-c * (v - L)) := by
    intro v hv
    have hv0 : 0 ≤ v := hL.trans hv
    have hcosh := SpectralKernel.cosh_le_exp_of_nonneg (show 0 ≤ r * v by positivity)
    have heL : Real.exp L = 2 / x := Real.exp_log (by positivity)
    have he : Real.exp (v - L) = x * (Real.exp v / 2) := by
      rw [Real.exp_sub, heL]
      field_simp
    have harg : v - L ≤ x * Real.cosh v := by
      have hlin : v - L ≤ Real.exp (v - L) := by linarith [Real.add_one_le_exp (v - L)]
      have hhalf : Real.exp v / 2 ≤ Real.cosh v := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)]
      rw [he] at hlin
      exact hlin.trans (mul_le_mul_of_nonneg_left hhalf hx.le)
    calc
      _ ≤ Real.exp (-x * Real.cosh v) * Real.exp (r * v) :=
        mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
      _ = Real.exp (-x * Real.cosh v + r * v) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (r * L - c * (v - L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = P * Real.exp (-c * (v - L)) := by rw [← Real.exp_add]; congr 1; ring
  have htailUpper : (∫ v in Ici L, SpectralKernel.integrand r x v) ≤ 2 * P := by
    calc
      _ ≤ ∫ v in Ici L, P * Real.exp (-c * (v - L)) :=
        setIntegral_mono_on htail ((integrable_exp_tail hc L).const_mul P) measurableSet_Ici hpoint
      _ = P * (1 / c) := by rw [integral_const_mul, integral_exp_tail hc L]
      _ ≤ P * 2 := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 / 2 : ℝ) ≤ c by dsimp [c]; linarith)
        norm_num at hi ⊢
        exact hi
      _ = _ := by ring
  have hpow : (2 / x) ^ r = P := by rw [Real.rpow_def_of_pos (by positivity)]; dsimp [P, L]; congr 1; ring
  rw [hpow]
  change (∫ v in Ici (0 : ℝ), SpectralKernel.integrand r x v) ≤ _
  nlinarith

end
end Erdos287.BesselTransform
