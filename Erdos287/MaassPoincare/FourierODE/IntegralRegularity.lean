module

public import Erdos287.MaassPoincare.FourierODE.WeakPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter Function
open AbsolutelyContinuousOnInterval
open scoped ContDiff Topology ENNReal

noncomputable section

lemma complexPrimitive_absolutelyContinuous {g : ℝ → ℂ} {a b c : ℝ}
    (h : IntervalIntegrable g volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, g t) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) => ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have ht : Tendsto (fun i => ∫⁻ x in s i, ‖g x‖ₑ ∂volume.restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero (ne_of_lt (intervalIntegrable_iff.mp h).hasFiniteIntegral)
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have ht' := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards with E
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  simp only [comp_apply, s]
  have he : ∀ᶠ E : ℕ × (ℕ → ℝ × ℝ) in totalLengthFilter ⊓ 𝓟 (disjWithin a b),
      E ∈ disjWithin a b := eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with E hE
  obtain ⟨hE1, hE2⟩ := mem_ofPred_eq ▸ hE
  rw [← integral_norm_eq_lintegral_enorm (h.aestronglyMeasurable_restrict_uIoc.restrict),
    integral_biUnion_finset _ (by simp +contextual [uIoc]) hE2]
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
      (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc])
      (by apply IntervalIntegrable.mono_set' h; grind [uIoc, uIcc]),
      Measure.restrict_restrict_of_subset (uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)),
      intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    exact norm_integral_le_integral_norm _
  · intro i hi
    unfold IntegrableOn
    have hs := uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi)
    rw [Measure.restrict_restrict_of_subset hs]
    exact (IntegrableOn.mono_set h.def'.norm hs).integrable

lemma complex_integral_eq_sub_of_absolutelyContinuous {f g : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (g x) x) :
    (∫ x in a..b, g x) = f b - f a := by
  have hP := complexPrimitive_absolutelyContinuous hg (show a ∈ uIcc a b by simp)
  let q : ℝ → ℂ := fun x => f x - ∫ t in a..x, g t
  have hq : AbsolutelyContinuousOnInterval q a b := hf.sub hP
  have hq0 : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt q 0 x := by
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with x hx hPx hxi
    convert (hx hxi).sub (hPx hxi a (by simp)) using 1
    exact (sub_self _).symm
  obtain ⟨C, hC⟩ := hq.const_of_ae_hasDerivAt_zero hq0
  have ha := hC a (by simp)
  have hb := hC b (by simp)
  dsimp only [q] at ha hb
  simp only [intervalIntegral.integral_same, sub_zero] at ha
  linear_combination ha - hb

lemma positivePrimitive_continuousOn {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) :
    ContinuousOn (fun x => ∫ t in (1 : ℝ)..x, g t) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  let a : ℝ := (min y 1) / 2
  let B : ℝ := max y 1 + 1
  have ha : 0 < a := div_pos (lt_min hy zero_lt_one) (by norm_num)
  have hay : a < y := by dsimp [a]; linarith [min_le_left y 1]
  have hyB : y < B := by dsimp [B]; linarith [le_max_left y 1]
  have haB : a ≤ B := (hay.trans hyB).le
  have hi : IntegrableOn g (uIcc a B) := by
    rw [uIcc_of_le haB]
    exact hg.integrableOn_compact_subset (fun t ht => ha.trans_le ht.1) isCompact_Icc
  have hh := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc))
    (show (1 : ℝ) ∈ uIcc a B by
      rw [uIcc_of_le haB]
      constructor
      · dsimp [a]; linarith [min_le_right y 1]
      · dsimp [B]; linarith [le_max_right y 1])
  exact (hh.continuousAt (by rw [uIcc_of_le haB]; exact Icc_mem_nhds hay hyB)).continuousWithinAt

lemma positive_intervalIntegrable {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ioi 0))
    {y : ℝ} (hy : 0 < y) : IntervalIntegrable g volume 1 y := by
  apply IntegrableOn.intervalIntegrable
  exact hg.integrableOn_compact_subset
    (fun t ht => (lt_min zero_lt_one hy).trans_le ht.1) isCompact_uIcc

lemma positivePrimitive_hasDerivAt {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0))
    {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x => ∫ t in (1 : ℝ)..x, g t) (g y) y := by
  exact intervalIntegral.integral_hasDerivAt_right
    (positive_intervalIntegrable (hg.locallyIntegrableOn measurableSet_Ioi) hy)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg y hy)
    (hg.continuousAt (isOpen_Ioi.mem_nhds hy))

lemma positivePrimitive_congr {f g : ℝ → ℂ}
    (hfg : ∀ᵐ t, 0 < t → f t = g t) {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, f t) = ∫ t in (1 : ℝ)..y, g t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hfg] with t ht hti
  exact ht ((lt_min zero_lt_one hy).trans_le (uIoc_subset_uIcc hti).1)

/-- Integration by parts for the actual primitive of a locally integrable complex function. -/
lemma integral_positive_test_deriv_smul_primitive {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, deriv φ y • (∫ t in (1 : ℝ)..y, g t)) = -(∫ y, φ y • g y) := by
  let a : ℝ := (min b 1) / 2
  let A : ℝ := max B 1 + 1
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  have ha : 0 < a := div_pos (lt_min hb zero_lt_one) (by norm_num)
  have hab : a < b := by dsimp [a]; linarith [min_le_left b 1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right b 1]
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B 1]
  have h1A : 1 ≤ A := by dsimp [A]; linarith [le_max_right B 1]
  have haA : a ≤ A := ha1.trans h1A
  have h1 : (1 : ℝ) ∈ uIcc a A := by rw [uIcc_of_le haA]; exact ⟨ha1, h1A⟩
  have hgint : IntervalIntegrable g volume a A := by
    apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le haA]
    exact (hg.integrableOn_compact_subset (fun y hy => ha.trans_le hy.1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hGac : AbsolutelyContinuousOnInterval G a A := complexPrimitive_absolutelyContinuous hgint h1
  have hφac : AbsolutelyContinuousOnInterval φ a A :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn.absolutelyContinuousOnInterval
  have hprod : AbsolutelyContinuousOnInterval (fun y => φ y • G y) a A := hφac.smul hGac
  have hGi : LocallyIntegrableOn G (Ioi 0) :=
    (positivePrimitive_continuousOn hg).locallyIntegrableOn measurableSet_Ioi
  have hφdi := integrable_positive_test_smul hGi
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
    (fun _ h => real_deriv_support_height_interval φ hcut h)
  have hφgi := integrable_positive_test_smul hg hφ.continuous hb hcut
  have hd : ∀ᵐ y, y ∈ uIcc a A →
      HasDerivAt (fun t => φ t • G t) (deriv φ y • G y + φ y • g y) y := by
    filter_upwards [hgint.ae_hasDerivAt_integral] with y hy hyi
    simpa only [add_comm, Pi.smul_apply] using!
      ((hφ.differentiable (by simp) y).hasDerivAt.smul (hy hyi 1 h1))
  have hI := complex_integral_eq_sub_of_absolutelyContinuous hprod
    (hφdi.add hφgi).intervalIntegrable hd
  have hφa : φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (hcut a hn).1
  have hφA : φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (hcut A hn).2
  rw [hφa, hφA, zero_smul, zero_smul, sub_zero] at hI
  change (∫ x in a..A, deriv φ x • G x + φ x • g x) = 0 at hI
  rw [intervalIntegral.integral_add hφdi.intervalIntegrable hφgi.intervalIntegrable] at hI
  have hsupport1 : support (fun y => deriv φ y • G y) ⊆ Ioc a A := by
    intro y hy
    have hh := real_deriv_support_height_interval φ hcut (left_ne_zero_of_smul hy)
    exact ⟨hab.trans_le hh.1, (hh.2.trans_lt hBA).le⟩
  have hsupport2 : support (fun y => φ y • g y) ⊆ Ioc a A := by
    intro y hy
    have hh := hcut y (left_ne_zero_of_smul hy)
    exact ⟨hab.trans_le hh.1, (hh.2.trans_lt hBA).le⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupport1,
    intervalIntegral.integral_eq_integral_of_support_subset hsupport2] at hI
  exact eq_neg_of_add_eq_zero_left hI

lemma integral_positive_test_secondDeriv_smul_secondPrimitive {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioi 0)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, iteratedDeriv 2 φ y • (∫ t in (1 : ℝ)..y, ∫ s in (1 : ℝ)..t, g s)) =
      ∫ y, φ y • g y := by
  have hGi : LocallyIntegrableOn (fun t => ∫ s in (1 : ℝ)..t, g s) (Ioi 0) :=
    (positivePrimitive_continuousOn hg).locallyIntegrableOn measurableSet_Ioi
  have hh := integral_positive_test_deriv_smul_primitive hGi
    (contDiff_infty_iff_deriv.mp hφ).2 hb
    (fun _ h => real_deriv_support_height_interval φ hcut h)
  rw [integral_positive_test_deriv_smul_primitive hg hφ hb hcut, neg_neg] at hh
  simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_zero] using hh

/-- A locally integrable distributional solution of `f'' = V f`, for continuous `V` on positive
heights, has an actual twice continuously differentiable representative solving the equation. -/
theorem exists_contDiff_two_rep_of_weak_ode {f V : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hV : ContinuousOn V (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • (V y * f y)) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 2 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 r y = V y * r y := by
  let g : ℝ → ℂ := fun y => V y * f y
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  let H : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, G t
  have hg : LocallyIntegrableOn g (Ioi 0) :=
    hf.continuousOn_mul hV isOpen_Ioi.isLocallyClosed
  have hGc : ContinuousOn G (Ioi 0) := positivePrimitive_continuousOn hg
  have hGi := hGc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hHc : ContinuousOn H (Ioi 0) := positivePrimitive_continuousOn hGi
  have hHi := hHc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hzero : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • (f y - H y)) = 0 := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    have hc : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
      intro y hy
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
      exact real_deriv_support_height_interval (deriv φ)
        (fun _ h => real_deriv_support_height_interval φ hcut h) hy
    have hφ2 : Continuous (iteratedDeriv 2 φ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
    simp only [smul_sub]
    rw [integral_sub (integrable_positive_test_smul hf hφ2 hb hc)
      (integrable_positive_test_smul hHi hφ2 hb hc), hweak φ hφ ⟨b, B, hb, hcut⟩,
      integral_positive_test_secondDeriv_smul_secondPrimitive hg hφ hb hcut, sub_self]
  obtain ⟨A, B, hAB⟩ := ae_eq_affine_of_weak_secondDeriv_zero_positive (hf.sub hHi) hzero
  let r : ℝ → ℂ := fun y => H y + A + (y : ℂ) * B
  have hr : ∀ᵐ y, 0 < y → f y = r y := by
    filter_upwards [hAB] with y hy hypos
    dsimp only [r]
    have hh := hy hypos
    change f y - H y = _ at hh
    linear_combination hh
  have hrc : ContinuousOn r (Ioi 0) :=
    (hHc.add continuousOn_const).add ((Complex.ofRealCLM.continuous.mul continuous_const).continuousOn)
  have hVr : ContinuousOn (fun y => V y * r y) (Ioi 0) := hV.mul hrc
  have hgr : ∀ᵐ y, 0 < y → g y = V y * r y := by
    filter_upwards [hr] with y hy hypos
    exact congrArg (fun z => V y * z) (hy hypos)
  have hGd : ∀ y, 0 < y → HasDerivAt G (V y * r y) y := by
    intro y hy
    have he : G =ᶠ[𝓝 y] (fun x => ∫ t in (1 : ℝ)..x, V t * r t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact positivePrimitive_congr hgr hx
    exact (positivePrimitive_hasDerivAt hVr hy).congr_of_eventuallyEq he
  have hrd : ∀ y, 0 < y → HasDerivAt r (G y + B) y := by
    intro y hy
    have hh := ((positivePrimitive_hasDerivAt hGc hy).add_const A).add
      (Complex.ofRealCLM.hasDerivAt.mul_const B)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using! hh
  have hrdd : ∀ y, 0 < y → HasDerivAt (deriv r) (V y * r y) y := by
    intro y hy
    have he : deriv r =ᶠ[𝓝 y] (fun x => G x + B) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact (hrd x hx).deriv
    exact ((hGd y hy).add_const B).congr_of_eventuallyEq he
  have hdrc : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    hVr.congr (fun y hy => (hrdd y hy).deriv)
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrdd y hy).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hdrc⟩
  refine ⟨r, ?_, hr, ?_⟩
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp, hdr1⟩
  · intro y hy
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using (hrdd y hy).deriv

end

end Erdos287.MaassPoincare
