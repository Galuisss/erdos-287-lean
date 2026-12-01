import Erdos287.DoubleHeight.MixedCutoffTrace
import Erdos287.DoubleHeight.SameSignVolterraProfile

/-! The actual same-sign mixed-cusp Watson cutoff trace and its finite geometric limit. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def normalizedCutoffSameSignWatsonProfile (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  (Real.pi / 2 : ℝ) • cutoffSameSignWatsonProfile φ D x

lemma normalizedCutoffSameSignWatsonProfile_zero_of_small {φ : ℝ → ℂ} {l U : ℝ}
    (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ)
    {x : ℝ} (hx : 0 < x) (hxl : x < l) :
    normalizedCutoffSameSignWatsonProfile φ D x = 0 := by
  unfold normalizedCutoffSameSignWatsonProfile cutoffSameSignWatsonProfile
  have hz (s : ℝ) : φ (geometricWatsonP x s) = 0 := by
    by_contra hn
    have hp := geometricWatsonP_pos hx s
    have hs := geometricWatsonP_sq_le x s
    have hc := (hcut _ hn).1
    nlinarith
  simp only [hz, zero_mul, smul_zero, integral_zero]

lemma doubleGeometricProfile_cutoffWatson_sameSign_normalized {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    doubleGeometricProfile (cutoffWatsonSchwartz hφ hl hD hcut) 1 1 x =
      (2 / Real.pi : ℝ) • normalizedCutoffSameSignWatsonProfile φ D x := by
  rw [doubleGeometricProfile_cutoffWatson_sameSign hφ hl hD hcut hx,
    normalizedCutoffSameSignWatsonProfile, smul_smul]
  have hc : (2 / Real.pi : ℝ) * (Real.pi / 2) = 1 := by field_simp
  rw [hc, one_smul]

def mixedSameSignCutoffGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ mixedPhysicalModuli hu hv hn hm hl,
    star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      normalizedCutoffSameSignWatsonProfile φ D (mixedPhysicalArgument n m q))

theorem mixedSameSignCutoffGeometricSum_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (mixedSameSignCutoffGeometricSum hu hv hn hm hl φ) atTop
      (𝓝 (mixedPhysicalGeometricSum hu hv hn hm hl (sameSignVolterraTransform φ))) := by
  apply tendsto_finset_sum
  intro q hq
  have ht := (cutoffSameSignWatsonProfile_tendsto_volterra hφ hl
    (mixedPhysicalArgument_pos hu hn hm q) hcut).const_smul (Real.pi / 2 : ℝ)
  have hc : (Real.pi / 2 : ℝ) * (2 / Real.pi) = 1 := by field_simp
  simp only [smul_smul, hc, one_smul] at ht
  exact (ht.const_smul (1 / mixedRealModulus q : ℝ)).const_mul _

theorem nativeDI_mixed_sameSign_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_gt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedSameSignCutoffGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_gt hm) hl φ D)) := by
  let hu0 : 0 < u := by omega
  let hn0 := ne_of_gt hn
  let hm0 := ne_of_gt hm
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  let B := cutoffWatsonSchwartz hφ hl hD hcut
  let A₀ := -(logWindowRadius A C + 1)
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → A₀ ≤ r ∧ r ≤ logWindowRadius A C + 1 := fun _ hr => logWindow_support hr
  have hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1 := by
    intro x y hxy
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have hψone : ∀ x y, B !₂[x, y] ≠ 0 → χ y = 1 := by
    intro x y hxy
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have ht := nativeDI_mixed_double_height_trace w hu hv n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  let S := mixedActiveModuliFinset hu0 hv (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : mixedPhysicalModuli hu0 hv hn0 hm0 hl ⊆ S := by
    apply mixedPhysicalModuli_subset_tensor hu0 hv hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hm, Int.cast_one]
  have hgeom : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (mixedPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • mixedSameSignCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
        normalizedCutoffSameSignWatsonProfile φ D (mixedPhysicalArgument n m q))) = mixedSameSignCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : mixedPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_mixedPhysicalModuli_iff hu0 hv hn0 hm0 hl q).mpr h))
      rw [normalizedCutoffSameSignWatsonProfile_zero_of_small hl hcut D (mixedPhysicalArgument_pos hu0 hn0 hm0 q) hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson_sameSign_normalized hφ hl hD hcut
      (mixedPhysicalArgument_pos hu0 hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, star (mixedKloostermanSum q m n) *
    ((1 / mixedRealModulus q : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (mixedPhysicalArgument n m q)))) at ht
  rw [hgeom] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_smul, hcanc, one_smul] using hr


end

end Erdos287.KuznetsovRadial
