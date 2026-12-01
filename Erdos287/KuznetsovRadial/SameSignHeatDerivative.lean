import Erdos287.KuznetsovRadial.SameSignAbelDerivative
import Erdos287.KuznetsovRadial.SameSignCosineFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The genuine heat-source derivative, its absolute decay, and its native Fourier multiplier. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ContDiff

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (u : ℝ) : ℂ :=
  Real.sinh u • deriv (physicalCosineSource g) (Real.cosh u)

lemma hasDerivAt_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u : ℝ) :
    HasDerivAt (cosineHeatProfile g) (cosineHeatDerivative g u) u := by
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.cosh u)).hasDerivAt).scomp u
    (Real.hasDerivAt_cosh u)

lemma deriv_cosineHeatProfile {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    deriv (cosineHeatProfile g) = cosineHeatDerivative g :=
  funext (fun u => (hasDerivAt_cosineHeatProfile g hY u).deriv)

lemma continuous_cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (cosineHeatDerivative g) := by
  have he : deriv (physicalCosineSource g) = (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) :=
    (funext (physicalCosineDerivativeSchwartz_apply g hY)).symm
  unfold cosineHeatDerivative
  rw [he]
  exact Real.continuous_sinh.smul ((physicalCosineDerivativeSchwartz g hY).continuous.comp Real.continuous_cosh)

lemma cosineHeatDerivative_neg {Y : ℝ} (g : LogTest Y) (u : ℝ) :
    cosineHeatDerivative g (-u) = -cosineHeatDerivative g u := by
  simp only [cosineHeatDerivative, Real.sinh_neg, Real.cosh_neg, neg_smul]

theorem norm_cosineHeatDerivative_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u : ℝ) :
    ‖cosineHeatDerivative g u‖ ≤
      (2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)) * Real.exp (-|u|) := by
  let F := physicalCosineDerivativeSchwartz g hY
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 (Real.cosh u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)] at hs
  have hsc : |Real.sinh u| ≤ Real.cosh u := by
    have hsq := Real.cosh_sq_sub_sinh_sq u
    nlinarith [Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  have hn : ‖cosineHeatDerivative g u‖ = |Real.sinh u| * ‖F (Real.cosh u)‖ := by
    rw [cosineHeatDerivative, ← physicalCosineDerivativeSchwartz_apply g hY, norm_smul, Real.norm_eq_abs]
  have hm : ‖cosineHeatDerivative g u‖ * Real.cosh u ≤ (SchwartzMap.seminorm ℂ 2 0) F := by
    rw [hn]
    calc
      _ ≤ Real.cosh u * ‖F (Real.cosh u)‖ * Real.cosh u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) (Real.cosh_pos u).le
      _ = (Real.cosh u) ^ 2 * ‖F (Real.cosh u)‖ := by ring
      _ ≤ _ := hs
  have he : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs u, Real.cosh_eq]
    linarith [Real.exp_pos (-|u|)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ ‖cosineHeatDerivative g u‖ * (2 * Real.cosh u) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ _ := by nlinarith

theorem integrable_cosineHeatDerivative {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (cosineHeatDerivative g) := by
  let C := 2 * (SchwartzMap.seminorm ℂ 2 0) (physicalCosineDerivativeSchwartz g hY)
  have hm : IntegrableOn (cosineHeatDerivative g) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hu' : u ≤ 0 := hu
    simpa only [one_mul, abs_of_nonpos hu', neg_neg] using norm_cosineHeatDerivative_le g hY u
  have hp : IntegrableOn (cosineHeatDerivative g) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C).mono'
      (continuous_cosineHeatDerivative g hY).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simpa only [neg_one_mul, abs_of_pos hu'] using norm_cosineHeatDerivative_le g hY u
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

/-- The actual derivative has the Fourier multiplier of the actual native same-sign transform. -/
theorem cosineHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (w : ℝ) :
    𝓕 (cosineHeatDerivative g) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) * sameSignTransform g.physical ((Real.pi * w : ℝ) : ℂ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hh := Real.fourier_deriv (integrable_cosineHeatProfile g hYp)
    (fun u => (hasDerivAt_cosineHeatProfile g hYp u).differentiableAt)
    (by rw [deriv_cosineHeatProfile g hYp]; exact integrable_cosineHeatDerivative g hYp)
  rw [deriv_cosineHeatProfile g hYp] at hh
  rw [congrFun hh w, cosineHeatProfile_fourier g hY w]
  simp only [smul_eq_mul, mul_neg, neg_mul]

end

end Erdos287.KuznetsovRadial
