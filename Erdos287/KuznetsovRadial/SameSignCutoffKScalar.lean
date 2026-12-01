import Erdos287.KuznetsovRadial.SameSignPhysicalCutoff
import Erdos287.KuznetsovRadial.SameSignVolterraKSource

/-! Actual scalar K-source cutoff convergence at every order strictly inside the native strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma measurable_physicalLogCutoff (R : ℝ) : Measurable (physicalLogCutoff R) := by
  unfold physicalLogCutoff
  exact Measurable.ite measurableSet_Ioi
    (watsonCutoff_contDiff.continuous.measurable.comp (Real.measurable_log.div_const R)) measurable_const

lemma integrable_sameSignVolterraKTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (fun p : ℝ => (sameSignVolterraSource g hY p / (p : ℂ)) * BesselTransform.K ν p) (Ioi 0) := by
  apply (integrable_volterraKSourceJoint g hY hν).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
    BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  unfold volterraKSourceJoint BesselTransform.kIntegrand
  ring

def cutoffVolterraKTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R : ℝ) (ν : ℂ) : ℂ :=
  ∫ p : ℝ in Ioi 0, (cutoffVolterraSource g hY R p / (p : ℂ)) * BesselTransform.K ν p

lemma cutoffVolterraKIntegrand_eq {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R p : ℝ) (ν : ℂ) :
    (cutoffVolterraSource g hY R p / (p : ℂ)) * BesselTransform.K ν p =
      physicalLogCutoff R p * ((sameSignVolterraSource g hY p / (p : ℂ)) * BesselTransform.K ν p) := by
  unfold cutoffVolterraSource
  ring

lemma integrable_cutoffVolterraKTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R : ℝ) {ν : ℂ} (hν : |ν.re| < 1) :
    IntegrableOn (fun p : ℝ => (cutoffVolterraSource g hY R p / (p : ℂ)) * BesselTransform.K ν p) (Ioi 0) := by
  simp_rw [cutoffVolterraKIntegrand_eq]
  exact (integrable_sameSignVolterraKTransform g hY hν).bdd_mul
    (measurable_physicalLogCutoff R).aestronglyMeasurable
    (Eventually.of_forall (norm_physicalLogCutoff_le_one R))

/-- Pointwise native K convergence is paid on the whole open order strip, independently of a spectral gap. -/
theorem cutoffVolterraKTransform_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => cutoffVolterraKTransform g hY R ν) atTop
      (𝓝 (sameSignVolterraKTransform g hY ν)) := by
  have hi := integrable_sameSignVolterraKTransform g hY hν
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ => ‖(sameSignVolterraSource g hY p / (p : ℂ)) * BesselTransform.K ν p‖)
  · exact Eventually.of_forall (fun R => (integrable_cutoffVolterraKTransform g hY R hν).aestronglyMeasurable)
  · exact Eventually.of_forall (fun R => Eventually.of_forall (fun p => by
      rw [cutoffVolterraKIntegrand_eq, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R p)))
  · exact hi.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hh := (physicalLogCutoff_tendsto hp).mul_const
      ((sameSignVolterraSource g hY p / (p : ℂ)) * BesselTransform.K ν p)
    simpa only [cutoffVolterraKIntegrand_eq, one_mul] using hh

end

end Erdos287.KuznetsovRadial
