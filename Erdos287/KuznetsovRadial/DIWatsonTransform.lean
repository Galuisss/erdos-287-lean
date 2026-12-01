import Erdos287.KuznetsovRadial.DIWatsonCoordinates

/-! The native DI opposite-sign transform of the actual geometric probe convolution. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

lemma norm_watsonProductKernel (ν : ℂ) (a b u : ℝ) :
    ‖watsonProductKernel ν a b u‖ =
      ‖BesselTransform.K (2 * ν) (2 * Real.sqrt (a * b) * Real.cosh u)‖ := by
  simp [watsonProductKernel, norm_mul, Complex.norm_exp]

theorem continuous_diProductLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) : Continuous (diProductLogKernel ν g h) := by
  rw [← diSpectralLogKernel_halfSkew]
  have hshift := continuous_diLogShift.comp (continuous_fst :
    Continuous (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
  exact (continuous_diSpectralLogKernel ν hg hh).comp
    (by unfold halfSkew; fun_prop)

theorem integrable_diProductLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    Integrable (diProductLogKernel ν g h) := by
  let c := 4 * Real.pi * Real.sqrt (l * k)
  have hc : 0 < c := by unfold c; positivity
  have hgr := (integrable_probe_exp hg hl hgcut).norm
  have hhz := (integrable_probe_exp hh hk hhcut).norm
  have hmajor := ((hgr.mul_prod (integrable_watsonEnvelope hc)).mul_prod hhz).mul_const
    (watsonBoundConstant (2 * ν) c)
  apply hmajor.mono' (continuous_diProductLogKernel ν hg hh).aestronglyMeasurable
  apply Eventually.of_forall
  rintro ⟨⟨R, u⟩, Z⟩
  dsimp only
  by_cases hg0 : g (Real.exp R) = 0
  · simp only [diProductLogKernel, hg0, norm_zero, zero_mul]
    positivity
  by_cases hh0 : h (Real.exp Z) = 0
  · simp only [diProductLogKernel, hh0, map_zero, mul_zero, norm_zero, mul_zero,
      zero_mul, le_refl]
  have hR := (hgcut (Real.exp R) hg0).1
  have hZ := (hhcut (Real.exp Z) hh0).1
  have hmul : l * k ≤ Real.exp R * Real.exp Z :=
    mul_le_mul hR hZ hk.le (Real.exp_pos R).le
  have hcd : c ≤ 4 * Real.pi * Real.sqrt (Real.exp R * Real.exp Z) := by
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) (by positivity)
  have hK := (nativeK_cosh_uniform_bounds (2 * ν) hc hcd u).1
  have hE : Real.exp (-(c / 2) * Real.cosh u) ≤ watsonEnvelope c u := by
    unfold watsonEnvelope
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [Real.one_le_cosh u])
  calc
    _ = (‖g (Real.exp R)‖ * ‖h (Real.exp Z)‖) *
        ‖BesselTransform.K (2 * ν)
          ((4 * Real.pi * Real.sqrt (Real.exp R * Real.exp Z)) * Real.cosh u)‖ := by
      simp only [diProductLogKernel, norm_mul, RCLike.norm_conj, norm_watsonProductKernel,
        sqrt_scaled_exp_product]
    _ ≤ (‖g (Real.exp R)‖ * ‖h (Real.exp Z)‖) *
        (watsonBoundConstant (2 * ν) c * watsonEnvelope c u) := by
      exact mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hE
        (watsonBoundConstant_pos (2 * ν) hc).le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem integrable_diSpectralLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    Integrable (diSpectralLogKernel ν g h) := by
  apply (integrable_halfSkew_iff continuous_diLogShift (continuous_diSpectralLogKernel ν hg hh)).mp
  rw [diSpectralLogKernel_halfSkew]
  exact integrable_diProductLogKernel ν hg hh hl hk hgcut hhcut

def nativeKAverage (ν : ℂ) (g : ℝ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * BesselTransform.K ν (2 * Real.pi * r))

lemma nativeKAverage_eq_log (ν : ℂ) (g : ℝ → ℂ) :
    nativeKAverage ν g =
      ∫ R : ℝ, g (Real.exp R) * BesselTransform.K ν (2 * Real.pi * Real.exp R) := by
  rw [nativeKAverage, ← integral_comp_exp]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro R
  dsimp only
  rw [smul_smul, show Real.exp R * (1 / Real.exp R) = 1 by field_simp, one_smul]

private theorem integral_three_second_last {f : ((ℝ × ℝ) × ℝ) → ℂ}
    (hf : Integrable f) :
    (∫ p, f p) = ∫ Z : ℝ, ∫ R : ℝ, ∫ u : ℝ, f ((R, u), Z) := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with Z hZ
  rw [Measure.volume_eq_prod, integral_prod _ hZ]

theorem integral_diProductLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    (∫ p, diProductLogKernel ν g h p) =
      nativeKAverage ν g * nativeKAverage ν (fun s => conj (h s)) := by
  rw [integral_three_second_last (integrable_diProductLogKernel ν hg hh hl hk hgcut hhcut),
    nativeKAverage_eq_log, nativeKAverage_eq_log]
  have hinner (R Z : ℝ) :
      (∫ u : ℝ, diProductLogKernel ν g h ((R, u), Z)) =
        (g (Real.exp R) * BesselTransform.K ν (2 * Real.pi * Real.exp R)) *
          (conj (h (Real.exp Z)) * BesselTransform.K ν (2 * Real.pi * Real.exp Z)) := by
    simp only [diProductLogKernel]
    rw [integral_const_mul,
      integral_watsonProductKernel ν (by positivity) (by positivity)]
    ring
  simp_rw [hinner]
  simp_rw [integral_mul_const]
  rw [integral_const_mul]

theorem integral_diSpectralLogKernel (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    (∫ p, diSpectralLogKernel ν g h p) =
      (1 / 2 : ℂ) * (nativeKAverage ν g * nativeKAverage ν (fun s => conj (h s))) := by
  have hs := integral_halfSkew continuous_diLogShift (continuous_diSpectralLogKernel ν hg hh)
  rw [diSpectralLogKernel_halfSkew,
    integral_diProductLogKernel ν hg hh hl hk hgcut hhcut] at hs
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hs
  norm_num [smul_eq_mul] at hs
  linear_combination -hs / 2

lemma diSpectralLogKernel_integral_fiber (ν : ℂ) (g h : ℝ → ℂ) (X : ℝ) :
    (∫ R : ℝ, ∫ u : ℝ, diSpectralLogKernel ν g h ((R, u), X)) =
      BesselTransform.K (2 * ν) (Real.exp X) * diGeometricProfile g h 1 (-1) (Real.exp X) := by
  rw [diGeometricProfile_eq_log_sinh, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro R
  dsimp only
  rw [← integral_const_mul]
  rfl

lemma diTransform_exp_integrand (ν : ℂ) (g h : ℝ → ℂ) (X : ℝ) :
    Real.exp X • (BesselTransform.K (2 * ν) (Real.exp X) *
      (diGeometricProfile g h 1 (-1) (Real.exp X) / (Real.exp X : ℂ))) =
        BesselTransform.K (2 * ν) (Real.exp X) * diGeometricProfile g h 1 (-1) (Real.exp X) := by
  rw [Complex.real_smul]
  field_simp

theorem integrable_diGeometricProfile_K_transform (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    IntegrableOn (fun x => BesselTransform.K (2 * ν) x *
      (diGeometricProfile g h 1 (-1) x / (x : ℂ))) (Ioi (0 : ℝ)) := by
  have hf := integrable_diSpectralLogKernel ν hg hh hl hk hgcut hhcut
  have hlog : Integrable (fun X : ℝ => BesselTransform.K (2 * ν) (Real.exp X) *
      diGeometricProfile g h 1 (-1) (Real.exp X)) := by
    apply hf.integral_prod_right.congr
    filter_upwards [hf.prod_left_ae] with X hX
    rw [Measure.volume_eq_prod, integral_prod _ hX]
    exact diSpectralLogKernel_integral_fiber ν g h X
  apply (integrable_comp_exp _).mp
  simp_rw [diTransform_exp_integrand]
  exact hlog

/-- The actual rational-phase Gram convolution has precisely the K×K DI transform. -/
theorem diGeometricProfile_K_transform (ν : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    (∫ x in Ioi (0 : ℝ), BesselTransform.K (2 * ν) x *
      (diGeometricProfile g h 1 (-1) x / (x : ℂ))) =
        (1 / 2 : ℂ) * (nativeKAverage ν g * nativeKAverage ν (fun s => conj (h s))) := by
  rw [← integral_comp_exp]
  simp_rw [diTransform_exp_integrand]
  rw [← integral_diSpectralLogKernel ν hg hh hl hk hgcut hhcut,
    integral_three_second_last (integrable_diSpectralLogKernel ν hg hh hl hk hgcut hhcut)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun X => (diSpectralLogKernel_integral_fiber ν g h X).symm)

/-- The exact `4/π` normalization of DI (1.23), on the actual geometric convolution. -/
theorem diGeometricProfile_oppositeSignTransform (t : ℂ) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    BesselTransform.oppositeSignTransform (diGeometricProfile g h 1 (-1)) t =
      (2 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * t) *
        (nativeKAverage (Complex.I * t) g *
          nativeKAverage (Complex.I * t) (fun s => conj (h s))) := by
  rw [BesselTransform.oppositeSignTransform,
    show 2 * Complex.I * t = 2 * (Complex.I * t) by ring,
    diGeometricProfile_K_transform (Complex.I * t) hg hh hl hk hgcut hhcut]
  ring

end

end Erdos287.KuznetsovRadial
