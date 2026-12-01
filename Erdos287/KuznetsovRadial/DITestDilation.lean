import Erdos287.KuznetsovRadial.CutoffWatsonProfile

/-! Actual physical dilations of compact DI tests and strong continuity of their K averages. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 800000

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def dilateDITest (φ : ℝ → ℂ) (s x : ℝ) : ℂ :=
  (1 / inverseWatsonRoot s : ℝ) • φ (x / inverseWatsonRoot s)

lemma dilateDITest_continuous {φ : ℝ → ℂ} (hφ : Continuous φ) (s : ℝ) :
    Continuous (dilateDITest φ s) := by
  exact (continuous_const : Continuous (fun _ : ℝ => (1 / inverseWatsonRoot s : ℝ))).smul
    (hφ.comp (continuous_id.div_const (inverseWatsonRoot s)))

lemma dilateDITest_support {φ : ℝ → ℂ} {l U : ℝ}
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s x : ℝ) (hx : dilateDITest φ s x ≠ 0) :
    l * inverseWatsonRoot s ≤ x ∧ x ≤ U * inverseWatsonRoot s := by
  have hn : φ (x / inverseWatsonRoot s) ≠ 0 := by
    intro h
    exact hx (by simp only [dilateDITest, h, smul_zero])
  have hh := hcut (x / inverseWatsonRoot s) hn
  exact ⟨(le_div_iff₀ (inverseWatsonRoot_pos s)).mp hh.1,
    (div_le_iff₀ (inverseWatsonRoot_pos s)).mp hh.2⟩

/-- The normalized physical dilation is exactly the height average of the inverse-Watson kernel. -/
theorem kTestProfile_dilate (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (s : ℝ) :
    kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s) =
      ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s) := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  have hs := integral_comp_mul_left_Ioi' (kTestIntegrand (doubleOrderCoordinate q) (dilateDITest φ s)) 0 hc
  simp only [mul_zero] at hs
  rw [kTestProfile, ← hs, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  dsimp only
  apply ContinuousMap.ext
  intro r
  simp only [kTestIntegrand, dilateDITest, inverseWatsonKernelProfile, klHeightDensity,
    ContinuousMap.smul_apply, complexifyProfile_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  dsimp only [c]
  rw [mul_div_cancel_left₀ _ hc.ne', show P * inverseWatsonRoot s = inverseWatsonRoot s * P by ring]
  field_simp

lemma integrable_dilatedKTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) :
    IntegrableOn (fun P => klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s))
      (Ioi (0 : ℝ)) := by
  have hk : ContinuousOn (fun P : ℝ => kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)) (Icc l U) := by
    intro P hP
    exact ContinuousAt.comp (f := fun P : ℝ => P * inverseWatsonRoot s) (x := P)
      (hasDerivAt_kProfile (doubleOrderCoordinate q)
        (mul_pos (hl.trans_le hP.1) (inverseWatsonRoot_pos s))).continuousAt
      (by fun_prop) |>.continuousWithinAt
  have hquot : ContinuousOn (fun P : ℝ => 1 / P) (Icc l U) :=
    continuousOn_const.div continuous_id.continuousOn (fun P hP => (hl.trans_le hP.1).ne')
  have hG : ContinuousOn (fun P : ℝ => complexifyProfile (inverseWatsonKernelProfile q P s)) (Icc l U) := by
    exact complexifyProfile.continuous.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 / inverseWatsonRoot s : ℝ)) (Icc l U)).smul hk)
  have hh : ContinuousOn (fun P => klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s)) (Icc l U) :=
    (hquot.smul hφ.continuousOn).smul hG
  apply (hh.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro P ⟨_, hP⟩
  have hz : φ P = 0 := by by_contra hn; exact hP (hcut P hn)
  simp only [klHeightDensity, hz, smul_zero, zero_smul]

lemma norm_dilatedKTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) {P : ℝ} (hP : 0 < P) :
    ‖klHeightDensity φ P • complexifyProfile (inverseWatsonKernelProfile q P s)‖ ≤
      ‖klHeightDensity φ P‖ * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l := by
  by_cases hz : φ P = 0
  · simp only [klHeightDensity, hz, smul_zero, zero_smul, norm_zero, zero_mul, le_refl]
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_complexifyProfile_le _).trans ((norm_inverseWatsonKernelProfile q hP s).trans
    (realK_antitone_argument _ hl (hcut P hz).1))

theorem continuous_kTestProfile_dilate (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Continuous (fun s : ℝ => kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s)) := by
  simp_rw [kTestProfile_dilate]
  apply continuous_of_dominated
    (bound := fun P => ‖klHeightDensity φ P‖ * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l)
  · intro s
    exact (integrable_dilatedKTestIntegrand q hφ hl hcut s).aestronglyMeasurable
  · intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
    exact norm_dilatedKTestIntegrand q hl hcut s hP
  · exact (klHeightDensity_integrable hφ hl hcut).norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
    exact (continuous_const : Continuous (fun _ : ℝ => klHeightDensity φ P)).smul
      (complexifyProfile.continuous.comp (continuous_inverseWatsonKernelProfile q hP))

theorem norm_kTestProfile_dilate (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (s : ℝ) :
    ‖kTestProfile (doubleOrderCoordinate q) (dilateDITest φ s)‖ ≤
      (∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l := by
  rw [kTestProfile_dilate, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((klHeightDensity_integrable hφ hl hcut).norm.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
  exact norm_dilatedKTestIntegrand q hl hcut s hP

lemma dilateDITest_zero (φ : ℝ → ℂ) : dilateDITest φ 0 = φ := by
  ext x
  simp only [dilateDITest, inverseWatsonRoot, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_one, div_one, one_smul]

end

end Erdos287.KuznetsovRadial
