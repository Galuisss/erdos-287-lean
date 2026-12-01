import Erdos287.KuznetsovRadial.SameSignInverseKernel

/-! The genuine native J inverse integral is absolutely convergent and continuous at every logarithmic height. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem integrable_sameSignInverseIntegrand {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : ℝ) :
    IntegrableOn (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => sameSignSearsWeight g t * sameSignRegularLogKernel t u)
      (volume.restrict (Ioi 0)) :=
    (continuous_sameSignSearsWeight g hY).aestronglyMeasurable.mul
      (measurable_sameSignRegularLogKernel u).aestronglyMeasurable
  apply ((integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul
    (sameSignKernelSlabBudget (Real.exp u) (Real.exp u))).mono' hm
  exact Eventually.of_forall (fun t => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab (A := u) (B := u) ⟨le_rfl, le_rfl⟩ t)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem continuous_sameSignSearsInverseLog {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (sameSignSearsInverseLog g) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro u
  let B := sameSignKernelSlabBudget (Real.exp (u - 1)) (Real.exp (u + 1))
  apply continuousAt_of_dominated (bound := fun t : ℝ => B * ‖sameSignSearsWeight g t‖)
  · exact Eventually.of_forall (fun v => (integrable_sameSignInverseIntegrand g hY v).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ v : ℝ in 𝓝 u, v ∈ Icc (u - 1) (u + 1) from
      Icc_mem_nhds (by linarith) (by linarith)] with v hv
    exact Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_sameSignRegularLogKernel_slab hv t) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · exact (integrable_sameSignSearsWeight g hY).norm.integrableOn.const_mul B
  · exact Eventually.of_forall (fun t =>
      (continuous_const.mul (continuous_sameSignRegularLogKernel t)).continuousAt)

def sameSignInversePairKernel {Y : ℝ} (g : LogTest Y) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (sameSignSearsWeight g p.1 * sameSignRegularLogKernel p.1 p.2) * φ p.2

theorem integrable_sameSignInversePairKernel {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (sameSignInversePairKernel g φ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨R, hR⟩ := hcφ.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := sameSignKernelSlabBudget (Real.exp (-R)) (Real.exp R)
  have hm : Measurable (sameSignInversePairKernel g φ) :=
    (((continuous_sameSignSearsWeight g hY).measurable.comp measurable_fst).mul
      measurable_sameSignRegularLogKernel_joint).mul (hφ.measurable.comp measurable_snd)
  apply (((integrable_sameSignSearsWeight g hY).norm.integrableOn).mul_prod
    ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul B)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    by_cases hp : φ p.2 = 0
    · simp only [sameSignInversePairKernel, hp, mul_zero, norm_zero, le_refl]
    · have hbound : |p.2| ≤ R := by
        simpa only [id_eq, Real.norm_eq_abs] using hR p.2 (subset_tsupport φ hp)
      have hh := norm_sameSignRegularLogKernel_slab (A := -R) (B := R) (abs_le.mp hbound) p.1
      rw [sameSignInversePairKernel, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))

theorem sameSignSearsInverseLog_pairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * φ u) = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignSearsWeight g t * (∫ u : ℝ, sameSignRegularLogKernel t u * φ u) := by
  have hh := integral_integral_swap (f := fun t u : ℝ => sameSignInversePairKernel g φ (t, u))
    (integrable_sameSignInversePairKernel g hY hφ hcφ)
  simp only [sameSignInversePairKernel] at hh
  simp_rw [mul_assoc, integral_const_mul] at hh
  simp_rw [sameSignSearsInverseLog, mul_assoc, ← integral_mul_const, integral_const_mul]
  rw [hh]
  simp only [mul_assoc]

end

end Erdos287.KuznetsovRadial
