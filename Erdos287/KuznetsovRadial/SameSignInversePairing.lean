import Erdos287.KuznetsovRadial.SameSignInverseRegularity

/-! Genuine Fubini pairing of the actual native inverse J integral with every physically dilated compact test. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma dilatedPhysical_exp {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    dilatedPhysical h a (Real.exp u) = h.profile (u - Real.log a) := by
  simp only [dilatedPhysical, LogTest.physical, ite_eq_left (div_pos (Real.exp_pos u) ha)]
  rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp]

def dilatedLogDual {Z : ℝ} (h : LogTest Z) (a u : ℝ) : ℂ := conj (h.profile (u - Real.log a))

lemma continuous_dilatedLogDual {Z : ℝ} (h : LogTest Z) (a : ℝ) : Continuous (dilatedLogDual h a) :=
  Complex.continuous_conj.comp (h.smooth.continuous.comp (continuous_id.sub continuous_const))

lemma compact_dilatedLogDual {Z : ℝ} (h : LogTest Z) (a : ℝ) : HasCompactSupport (dilatedLogDual h a) := by
  have hh : HasCompactSupport (fun u : ℝ => h.profile (u - Real.log a)) := by
    have hc := h.compact.comp_homeomorph (Homeomorph.addRight (-Real.log a))
    change HasCompactSupport (fun u : ℝ => h.profile (u + -Real.log a)) at hc
    simpa only [sub_eq_add_neg] using hc
  exact hh.comp_left (map_zero _)

lemma sameSignTransform_eq_fullLogKernel (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f t = ∫ u : ℝ, sameSignKernel t (Real.exp u) * f (Real.exp u) := by
  rw [sameSignTransform_eq_physicalKernel, ← integral_comp_exp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only
    rw [Complex.real_smul]
    have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    field_simp)

lemma sameSignRegularLogKernel_dual {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : t ≠ 0) :
    (∫ u : ℝ, sameSignRegularLogKernel t u * dilatedLogDual h a u) =
      conj (sameSignTransform (dilatedPhysical h a) (t : ℂ)) := by
  rw [sameSignTransform_eq_fullLogKernel, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [sameSignRegularLogKernel_eq ht, map_mul,
      conj_sameSignKernel_real_nonzero ht (Real.exp_pos u), dilatedPhysical_exp h ha])

theorem sameSignSearsInverseLog_dilated_pairing {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, sameSignSearsInverseLog g u * conj (dilatedPhysical h a (Real.exp u))) =
      (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, sameSignDilatedEnergyDensity g h a t := by
  simp_rw [dilatedPhysical_exp h ha]
  change (∫ u : ℝ, sameSignSearsInverseLog g u * dilatedLogDual h a u) = _
  rw [sameSignSearsInverseLog_pairing g hY (continuous_dilatedLogDual h a) (compact_dilatedLogDual h a)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [sameSignRegularLogKernel_dual h ha ht.ne']
  rfl

lemma dilated_physical_pairing_log (f : ℝ → ℂ) {Z : ℝ} (h : LogTest Z) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, f x * conj (dilatedPhysical h a x) / (x : ℂ)) =
      ∫ u : ℝ, f (Real.exp u) * dilatedLogDual h a u := by
  rw [← integral_comp_exp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedLogDual]
    rw [dilatedPhysical_exp h ha, Complex.real_smul]
    have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    field_simp)

end

end Erdos287.KuznetsovRadial
