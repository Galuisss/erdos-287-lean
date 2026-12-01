import Erdos287.KuznetsovRadial.SameSignHankelDecay

/-! Actual iterated Abel inversion through radial plane integration. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem integrable_radialSquareShift_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) (f : ℝ → E) :
    IntegrableOn (fun t : ℝ => t • f (Real.sqrt (q ^ 2 + t ^ 2))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ => r • f r) (Ioi q) := by
  have hh := integrable_abelSquareRadius_iff hq (fun r => abelSquareRadius q r • f r)
  have heL : (fun t : ℝ => abelSquareRadius q (Real.sqrt (q ^ 2 + t ^ 2)) •
      f (Real.sqrt (q ^ 2 + t ^ 2))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => t • f (Real.sqrt (q ^ 2 + t ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abelSquareRadius_sqrt_add_sq hq (le_of_lt ht)]
  have heR : (fun r : ℝ => (r / abelSquareRadius q r) • (abelSquareRadius q r • f r))
      =ᵐ[volume.restrict (Ioi q)] (fun r : ℝ => r • f r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [smul_smul, div_mul_cancel₀ _ (abelSquareRadius_pos hq hr).ne']
  exact (integrable_congr heL).symm.trans (hh.trans (integrable_congr heR))

lemma integrable_radialShift_hankelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun r : ℝ => r • hankelSourceTransform g (Real.sqrt (q ^ 2 + r ^ 2))) (Ioi 0) := by
  apply (integrable_radialSquareShift_iff hq (hankelSourceTransform g)).mpr
  have hh := (integrable_hankelSourceTransform_weight g hY).mono_set (Ioi_subset_Ioi hq.le)
  apply hh.congr
  exact Eventually.of_forall (fun r => by dsimp only; rw [Complex.real_smul])

def radialAbelPlane {Y : ℝ} (g : LogTest Y) (q : ℝ) (z : ℂ) : ℂ :=
  hankelSourceTransform g (Real.sqrt (q ^ 2 + ‖z‖ ^ 2))

theorem radialAbelPlane_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) :
    (∫ z : ℂ, radialAbelPlane g q z) =
      (2 * Real.pi : ℝ) • ∫ s : ℝ in Ioi q, s • hankelSourceTransform g s := by
  have hr := integrable_radialShift_hankelSource g hY hq
  have hθ : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo (-Real.pi) Real.pi) := integrableOn_const (by simp)
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 • hankelSourceTransform g (Real.sqrt (q ^ 2 + p.1 ^ 2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    apply (hr.mul_prod hθ).congr
    exact Eventually.of_forall (fun p => by simp only [mul_one])
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [radialAbelPlane, Complex.norm_polarCoord_symm, sq_abs]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod _ hp]
  simp only [Prod.fst, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, integral_smul, integral_radialSquareShift hq]

def twiceAbelSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ t : ℝ, physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2))

lemma doubleHankelAbelRow_integral_inner {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q t : ℝ) :
    (∫ u : ℝ, doubleHankelAbelRow g q (t, u)) =
      2 * physicalCosineSource g (Real.sqrt (q ^ 2 + t ^ 2)) := by
  have hh := physicalCosineSource_eq_hankelAbelRow g hY (Real.sqrt (q ^ 2 + t ^ 2))
  simpa only [doubleHankelAbelRow, Prod.fst, Prod.snd, hankelAbelRow,
    Real.sq_sqrt (show 0 ≤ q ^ 2 + t ^ 2 by positivity), add_assoc] using hh.symm

lemma doubleHankelAbelRow_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = 2 * twiceAbelSource g q := by
  rw [integral_prod _ (integrable_doubleHankelAbelRow g hY hq)]
  simp_rw [doubleHankelAbelRow_integral_inner g hY q]
  rw [integral_const_mul]
  rfl

lemma doubleHankelAbelRow_eq_radialPlane_integral {Y : ℝ} (g : LogTest Y) (q : ℝ) :
    (∫ p : ℝ × ℝ, doubleHankelAbelRow g q p ∂volume.prod volume) = ∫ z : ℂ, radialAbelPlane g q z := by
  have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (radialAbelPlane g q)
  rw [Measure.volume_eq_prod] at hh
  convert hh using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    dsimp only [doubleHankelAbelRow, radialAbelPlane]
    have hn : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd_symm_apply, pow_two]
    rw [hn]
    congr 1
    congr 1
    ring)

/-- Two actual Abel row integrals recover the true high-radius Hankel tail mass. -/
theorem twiceAbelSource_eq_hankelTail {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 ≤ q) :
    twiceAbelSource g q = (Real.pi : ℂ) * ∫ s : ℝ in Ioi q, (s : ℂ) * hankelSourceTransform g s := by
  have hh := doubleHankelAbelRow_eq_radialPlane_integral g q
  rw [doubleHankelAbelRow_integral g hY hq, radialAbelPlane_integral g hY (lt_of_lt_of_le zero_lt_one hq)] at hh
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hh
  linear_combination hh / 2

end

end Erdos287.KuznetsovRadial
