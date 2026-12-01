import Erdos287.KuznetsovRadial.OrdinaryCutoffTrace
import Erdos287.KuznetsovRadial.SameSignMixedCutoffTrace
import Erdos287.DoubleHeight.SameSignWatsonDiagonal

/-! The ordinary same-sign cutoff trace, including its exact native diagonal. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution
open scoped Topology ContDiff ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def ordinarySameSignCutoffDiagonal (φ : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ P in Ioi (0 : ℝ), φ P

def ordinarySameSignCutoffGeometricSum (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli N hn hm hl,
    conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      normalizedCutoffSameSignWatsonProfile φ D (ordinaryPhysicalArgument n m q))

theorem ordinarySameSignCutoffGeometricSum_tendsto (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (ordinarySameSignCutoffGeometricSum N hn hm hl φ) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N hn hm hl (sameSignVolterraTransform φ))) := by
  apply tendsto_finset_sum
  intro q hq
  have ht := (cutoffSameSignWatsonProfile_tendsto_volterra hφ hl
    (ordinaryPhysicalArgument_pos hn hm q) hcut).const_smul (Real.pi / 2 : ℝ)
  have hc : (Real.pi / 2 : ℝ) * (2 / Real.pi) = 1 := by field_simp
  simp only [smul_smul, hc, one_smul] at ht
  exact (ht.const_smul (1 / (q.val : ℝ) : ℝ)).const_mul _

theorem nativeDI_ordinary_sameSign_cutoff_trace {N : ℕ} (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_gt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((if n = m then ordinarySameSignCutoffDiagonal φ else 0) +
        ordinarySameSignCutoffGeometricSum N (ne_of_gt hn) (ne_of_gt hm) hl φ D)) := by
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
  have ht := nativeDI_ordinary_double_height_trace hN n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  let S := activeModuliFinset N (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : ordinaryPhysicalModuli N hn0 hm0 hl ⊆ S := by
    apply ordinaryPhysicalModuli_subset_tensor hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hm, Int.cast_one]
  have hgeom : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (ordinaryPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • ordinarySameSignCutoffGeometricSum N hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
        normalizedCutoffSameSignWatsonProfile φ D (ordinaryPhysicalArgument n m q))) = ordinarySameSignCutoffGeometricSum N hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : ordinaryPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mpr h))
      rw [normalizedCutoffSameSignWatsonProfile_zero_of_small hl hcut D (ordinaryPhysicalArgument_pos hn0 hm0 q) hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson_sameSign_normalized hφ hl hD hcut
      (ordinaryPhysicalArgument_pos hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian hN (j : ℝ))
      (bandLaplacian_isSelfAdjoint hN (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 ((if n = m then doubleDiagonal B else 0) + ∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 ((if n = m then doubleDiagonal B else 0) + ∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
    ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (ordinaryPhysicalArgument n m q)))) at ht
  have hdiag : doubleDiagonal B = (2 / Real.pi : ℝ) • ordinarySameSignCutoffDiagonal φ := by
    rw [doubleDiagonal_cutoffWatson hφ hl hD hcut]
    unfold ordinarySameSignCutoffDiagonal
    rw [smul_smul]
    congr 1
    field_simp
  rw [hgeom, hdiag] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_add, smul_ite, smul_zero, smul_smul, hcanc, one_smul] using hr

end
end Erdos287.KuznetsovRadial
