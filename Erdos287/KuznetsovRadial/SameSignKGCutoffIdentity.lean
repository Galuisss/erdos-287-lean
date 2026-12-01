import Erdos287.KuznetsovRadial.SameSignSonineBounds
import Erdos287.KuznetsovRadial.SameSignCosineApproxIdentity

/-! The exact finite-cutoff Sonine formula, with an absolutely integrable joint kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def kgCutoffCosKernel (D p s : ℝ) : ℂ :=
  ∫ d : ℝ, watsonCutoff (d / D) *
    Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))

def kgCutoffSonineJoint (D p s : ℝ) (dr : ℝ × ℝ) : ℂ :=
  watsonCutoff (dr.1 / D) *
    (Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ)) * sonineBesselKernel p s dr.2)

lemma norm_kgCutoffSonineJoint_le (D p s : ℝ) (dr : ℝ × ℝ) :
    ‖kgCutoffSonineJoint D p s dr‖ ≤
      ‖watsonCutoff (dr.1 / D)‖ * ‖sonineBesselKernel p s dr.2‖ := by
  have hc : ‖Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  simp only [kgCutoffSonineJoint, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _)

lemma norm_kgCutoffSonineJoint_le_exp (D p : ℝ) {s r : ℝ} (hs : 0 ≤ s)
    (hr : r ∈ Icc 0 s) (d : ℝ) :
    ‖kgCutoffSonineJoint D p s (d, r)‖ ≤
      ‖watsonCutoff (d / D)‖ * Real.exp (p ^ 2 * s ^ 2 / 4) := by
  exact (norm_kgCutoffSonineJoint_le D p s (d, r)).trans
    (mul_le_mul_of_nonneg_left (norm_sonineBesselKernel_le hs hr) (norm_nonneg _))

lemma integrable_kgCutoffSonineJoint {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    Integrable (kgCutoffSonineJoint D p s)
      (volume.prod (volume.restrict (Ioc 0 s))) := by
  have hχ : Integrable (fun d : ℝ => watsonCutoff (d / D)) :=
    (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).integrable_of_hasCompactSupport
      (compact_watsonCutoff_scaled hD)
  have hK : IntegrableOn (sonineBesselKernel p s) (Ioc 0 s) :=
    (continuous_sonineBesselKernel p s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Continuous (kgCutoffSonineJoint D p s) := by
    have hcos : Continuous (fun dr : ℝ × ℝ =>
        Complex.cos (((dr.1 * dr.2 : ℝ) : ℂ))) := by fun_prop
    unfold kgCutoffSonineJoint
    exact ((watsonCutoff_contDiff.continuous.comp
      (continuous_fst.div_const D)).mul
        (hcos.mul ((continuous_sonineBesselKernel p s).comp continuous_snd)))
  exact (hχ.norm.mul_prod hK.norm).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (norm_kgCutoffSonineJoint_le D p s))

lemma integrable_watsonCutoff_cos {D : ℝ} (hD : D ≠ 0) (s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) *
      Complex.cos (((s * d : ℝ) : ℂ))) := by
  exact ((watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul
    (by fun_prop)).integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

lemma integrable_kgCutoffCosKernel {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) *
      Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))) := by
  exact ((watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul
    (by fun_prop)).integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

/-- Actual finite `D` Sonine/Fourier formula for the physical Klein–Gordon cosine. -/
theorem kgCutoffCosKernel_eq_sonine {D : ℝ} (hD : 0 < D) (p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    kgCutoffCosKernel D p s =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) -
        (Real.pi * p ^ 2 * s * D : ℝ) •
          ∫ r : ℝ in 0..s, watsonCosineDensity (D * r) * sonineBesselKernel p s r := by
  let c : ℂ := (p : ℂ) ^ 2 * (s : ℂ) / 2
  have hj := integrable_kgCutoffSonineJoint hD.ne' p s
  have htail : Integrable (fun d : ℝ => c * ∫ r : ℝ in Ioc 0 s,
      kgCutoffSonineJoint D p s (d, r)) := hj.integral_prod_left.const_mul c
  have he (d : ℝ) : watsonCutoff (d / D) *
      Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) =
      watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) -
        c * ∫ r : ℝ in Ioc 0 s, kgCutoffSonineJoint D p s (d, r) := by
    rw [add_comm (p ^ 2) (d ^ 2), cos_sqrt_eq_sonine d p hs,
      intervalIntegral.integral_of_le hs]
    change watsonCutoff (d / D) * (Complex.cos (((d * s : ℝ) : ℂ)) -
      c * ∫ r : ℝ in Ioc 0 s, Complex.cos (((d * r : ℝ) : ℂ)) * sonineBesselKernel p s r) =
        watsonCutoff (d / D) * Complex.cos (((s * d : ℝ) : ℂ)) -
          c * ∫ r : ℝ in Ioc 0 s, watsonCutoff (d / D) *
            (Complex.cos (((d * r : ℝ) : ℂ)) * sonineBesselKernel p s r)
    rw [integral_const_mul, mul_comm s d]
    ring
  unfold kgCutoffCosKernel
  simp_rw [he]
  rw [integral_sub (integrable_watsonCutoff_cos hD.ne' s) htail,
    integral_watsonCutoff_cos hD s, integral_const_mul,
    integral_integral_swap (f := fun d r : ℝ => kgCutoffSonineJoint D p s (d, r)) hj]
  congr 1
  have hi (r : ℝ) : (∫ d : ℝ, kgCutoffSonineJoint D p s (d, r)) =
      (2 * Real.pi * D : ℝ) •
        (watsonCosineDensity (D * r) * sonineBesselKernel p s r) := by
    simp only [kgCutoffSonineJoint, ← mul_assoc]
    have hm (d : ℝ) : Complex.cos (((d * r : ℝ) : ℂ)) =
        Complex.cos (((r * d : ℝ) : ℂ)) := by rw [mul_comm d r]
    simp_rw [hm]
    rw [integral_mul_const]
    rw [integral_watsonCutoff_cos hD r, smul_mul_assoc]
  simp_rw [hi]
  rw [integral_smul, ← intervalIntegral.integral_of_le hs]
  simp only [c, Complex.real_smul]
  push_cast
  ring

theorem kgCutoffCosKernel_eq_cosineIntervalAverage {D : ℝ} (hD : 0 < D) (p : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    kgCutoffCosKernel D p s =
      (2 * Real.pi * D : ℝ) • watsonCosineDensity (D * s) -
        (Real.pi * p ^ 2 * s : ℝ) •
          cosineIntervalAverage (sonineBesselKernel p s) D s := by
  rw [kgCutoffCosKernel_eq_sonine hD p hs, cosineIntervalAverage, smul_smul]


end

end Erdos287.KuznetsovRadial
