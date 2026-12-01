module

public import Erdos287.MaassPoincare.FourierODE
public import Erdos287.MaassPoincare.CompactSeed
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

/-- The primitive of a smooth positive-height test with zero integral again has compact support
inside the positive heights. -/
lemma exists_positive_compact_primitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hzero : ∫ y, φ y = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∃ a A : ℝ, 0 < a ∧ ∀ y, ψ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧ deriv ψ = φ := by
  let a := b / 2
  let A := max B b + 1
  let ψ : ℝ → ℝ := fun y => ∫ t in a..y, φ t
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B b]
  have hd : ∀ y, HasDerivAt ψ (φ y) y := fun y =>
    (hφ.continuous.integral_hasStrictDerivAt a y).hasDerivAt
  have hder : deriv ψ = φ := funext (fun y => (hd y).deriv)
  have hs : ContDiff ℝ ∞ ψ := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun y => (hd y).differentiableAt, hder.symm ▸ hφ⟩
  refine ⟨ψ, hs, ⟨a, A, ha, ?_⟩, hder⟩
  intro y hy
  constructor
  · by_contra hn
    have hya : y < a := lt_of_not_ge hn
    apply hy
    change (∫ t in a..y, φ t) = 0
    calc
      _ = ∫ _t in a..y, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hya.le] at ht
        by_contra ht0
        exact (not_le_of_gt (ht.2.trans_lt hab)) (hcut t ht0).1
      _ = 0 := by simp
  · by_contra hn
    have hAy : A < y := lt_of_not_ge hn
    apply hy
    change (∫ t in a..y, φ t) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hzero]
    intro t ht
    exact ⟨hab.trans_le (hcut t ht).1, ((hcut t ht).2.trans_lt (hBA.trans hAy)).le⟩

lemma integrable_positive_test_smul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Integrable (fun y => φ y • f y) := by
  have hs : Function.support (fun y => φ y • f y) ⊆ Icc b B := by
    intro y hy
    exact hcut y (left_ne_zero_of_smul hy)
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hfi := hf.integrableOn_compact_subset
    (show Icc b B ⊆ Ioi 0 from fun y hy => hb.trans_le hy.1) isCompact_Icc
  exact hfi.continuousOn_smul hφ.continuousOn isCompact_Icc

def positiveUnitTest : ℝ → ℝ := heightBump.normed volume

lemma positiveUnitTest_contDiff : ContDiff ℝ ∞ positiveUnitTest :=
  heightBump.contDiff_normed

lemma positiveUnitTest_integral : ∫ y, positiveUnitTest y = 1 :=
  heightBump.integral_normed

lemma positiveUnitTest_support {y : ℝ} (hy : positiveUnitTest y ≠ 0) :
    1 ≤ y ∧ y ≤ 3 := by
  have hh : heightBump y ≠ 0 := by
    exact left_ne_zero_of_mul (show heightBump y * (∫ x, heightBump x)⁻¹ ≠ 0 by
      simpa only [positiveUnitTest, ContDiffBump.normed_def, div_eq_mul_inv] using hy)
  have hc : compactSeed y ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hs := compactSeed_support hc
  constructor <;> linarith

lemma exists_positive_compact_primitive_sub_mass {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∃ a A : ℝ, 0 < a ∧ ∀ y, ψ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧
      deriv ψ = fun y => g y - (∫ t, g t) * positiveUnitTest y := by
  let m := ∫ y, g y
  let φ : ℝ → ℝ := fun y => g y - m * positiveUnitTest y
  have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul positiveUnitTest_contDiff)
  have hφcut : ∀ y, φ y ≠ 0 → min b 1 ≤ y ∧ y ≤ max B 3 := by
    intro y hy
    by_cases hgy : g y = 0
    · have hηy : positiveUnitTest y ≠ 0 := by
        intro h
        exact hy (by simp only [φ, hgy, h, mul_zero, sub_self])
      exact ⟨(min_le_right b 1).trans (positiveUnitTest_support hηy).1,
        (positiveUnitTest_support hηy).2.trans (le_max_right B 3)⟩
    · exact ⟨(min_le_left b 1).trans (hcut y hgy).1,
        (hcut y hgy).2.trans (le_max_left B 3)⟩
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
    intro y hy
    by_contra hn
    exact hy (hcut y hn)
  have hφzero : ∫ y, φ y = 0 := by
    have hη : Integrable positiveUnitTest := heightBump.integrable_normed
    change (∫ y, g y - m * positiveUnitTest y) = 0
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc)
      (hη.const_mul m), integral_const_mul, positiveUnitTest_integral]
    simp only [m, mul_one, sub_self]
  exact exists_positive_compact_primitive hφ (lt_min hb (by norm_num)) hφcut hφzero

lemma real_deriv_support_height_interval (φ : ℝ → ℝ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : deriv φ y ≠ 0) : b ≤ y ∧ y ≤ B :=
  (closure_minimal (show Function.support φ ⊆ Icc b B from fun _ h => hcut _ h)
    isClosed_Icc) (support_deriv_subset hy)

/-- A locally integrable function with zero weak derivative on the positive half-line is constant
almost everywhere. -/
theorem ae_eq_const_of_weak_deriv_zero_positive {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      ∫ y, deriv φ y • f y = 0) :
    ∃ C : ℂ, ∀ᵐ y, 0 < y → f y = C := by
  let C : ℂ := ∫ y, positiveUnitTest y • f y
  have hηi := integrable_positive_test_smul hf positiveUnitTest_contDiff.continuous
    (by norm_num : (0 : ℝ) < 1) (fun _ h => positiveUnitTest_support h)
  refine ⟨C, ?_⟩
  have hh : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, g y • f y) = (∫ y, g y) • C := by
    intro g hg hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    let m := ∫ y, g y
    let φ : ℝ → ℝ := fun y => g y - m * positiveUnitTest y
    have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul positiveUnitTest_contDiff)
    have hφcut : ∀ y, φ y ≠ 0 → min b 1 ≤ y ∧ y ≤ max B 3 := by
      intro y hy
      by_cases hgy : g y = 0
      · have hηy : positiveUnitTest y ≠ 0 := by
          intro h
          exact hy (by simp only [φ, hgy, h, mul_zero, sub_self])
        exact ⟨(min_le_right b 1).trans (positiveUnitTest_support hηy).1,
          (positiveUnitTest_support hηy).2.trans (le_max_right B 3)⟩
      · exact ⟨(min_le_left b 1).trans (hcut y hgy).1,
          (hcut y hgy).2.trans (le_max_left B 3)⟩
    have hgc : HasCompactSupport g := by
      apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
      intro y hy
      by_contra hn
      exact hy (hcut y hn)
    have hφzero : ∫ y, φ y = 0 := by
      have hη : Integrable positiveUnitTest := heightBump.integrable_normed
      change (∫ y, g y - m * positiveUnitTest y) = 0
      rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc)
        (hη.const_mul m), integral_const_mul, positiveUnitTest_integral]
      simp only [m, mul_one, sub_self]
    obtain ⟨ψ, hψ, hψcut, hder⟩ := exists_positive_compact_primitive hφ
      (lt_min hb (by norm_num)) hφcut hφzero
    have hz := hweak ψ hψ hψcut
    rw [hder] at hz
    have hgi := integrable_positive_test_smul hf hg.continuous hb hcut
    have hi : Integrable (fun y => (m * positiveUnitTest y) • f y) := by
      simpa only [Pi.smul_apply, mul_smul] using! hηi.smul m
    have he : (∫ y, φ y • f y) = (∫ y, g y • f y) - m • C := by
      simp only [φ, sub_smul]
      rw [integral_sub hgi hi]
      simp only [mul_smul]
      rw [integral_smul]
    rw [he] at hz
    exact sub_eq_zero.mp hz
  have hfc : LocallyIntegrableOn (fun y => f y - C) (Ioi 0) :=
    hf.sub (continuous_const.locallyIntegrable.locallyIntegrableOn (Ioi 0))
  have hzero := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfc
    (fun g hg hgc hgs => ?_)
  · filter_upwards [hzero] with y hy hypos
    exact sub_eq_zero.mp (hy hypos)
  · have hcompact : IsCompact (tsupport g) := hgc
    by_cases he : (tsupport g).Nonempty
    · obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn he continuous_id.continuousOn
      obtain ⟨B, hB, hmax⟩ := hcompact.exists_isMaxOn he continuous_id.continuousOn
      have hb0 : 0 < b := hgs hb
      have hcut : ∀ y, g y ≠ 0 → b ≤ y ∧ y ≤ B :=
        fun y hy => ⟨hmin (subset_tsupport g hy), hmax (subset_tsupport g hy)⟩
      have hgi := integrable_positive_test_smul hf hg.continuous hb0 hcut
      have hgconst : Integrable (fun y => g y • C) :=
        (hg.continuous.integrable_of_hasCompactSupport hgc).smul_const C
      simp only [smul_sub]
      rw [integral_sub hgi hgconst, integral_smul_const,
        hh g hg ⟨b, B, hb0, hcut⟩, sub_self]
    · have hg0 : g = 0 := by
        ext y
        by_contra hn
        exact he ⟨y, subset_tsupport g hn⟩
      simp only [hg0, Pi.zero_apply, zero_smul, integral_zero]

lemma integral_id_mul_deriv_positive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {b B : ℝ} (_hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, y * deriv φ y) = -(∫ y, φ y) := by
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
    intro y hy
    by_contra hn
    exact hy (hcut y hn)
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hi : Integrable (fun y => y * deriv φ y) := by
    apply (continuous_id.mul hd.continuous).integrable_of_hasCompactSupport
    exact hc.deriv.mul_left
  have h0 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => y) (u' := fun _ => 1) (v := φ) (v' := deriv φ)
    (fun y _ => hasDerivAt_id y)
    (fun y _ => (hφ.differentiable (by simp) y).hasDerivAt)
    hi (by
      change Integrable (fun y : ℝ => 1 * φ y) volume
      simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    ((continuous_id.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
  simpa only [Pi.mul_apply, one_mul] using h0

/-- A locally integrable solution of `D²f=0` is represented by an affine function. -/
theorem ae_eq_affine_of_weak_secondDeriv_zero_positive {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      ∫ y, iteratedDeriv 2 φ y • f y = 0) :
    ∃ A B : ℂ, ∀ᵐ y, 0 < y → f y = A + (y : ℂ) * B := by
  let D : ℂ := ∫ y, deriv positiveUnitTest y • f y
  have hdη := (contDiff_infty_iff_deriv.mp positiveUnitTest_contDiff).2
  have hηdi : Integrable (fun y => deriv positiveUnitTest y • f y) :=
    integrable_positive_test_smul hf hdη.continuous (by norm_num : (0 : ℝ) < 1)
      (fun _ h => real_deriv_support_height_interval _ (fun _ hh => positiveUnitTest_support hh) h)
  have hfirst : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, deriv φ y • f y) = (∫ y, φ y) • D := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    obtain ⟨ψ, hψ, hψcut, he⟩ := exists_positive_compact_primitive_sub_mass hφ hb hcut
    have hz := hweak ψ hψ hψcut
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, he] at hz
    have he' : deriv (fun y => φ y - (∫ t, φ t) * positiveUnitTest y) =
        fun y => deriv φ y - (∫ t, φ t) * deriv positiveUnitTest y := by
      funext y
      simpa only [Pi.sub_apply] using!
        ((hφ.differentiable (by simp) y).hasDerivAt.sub
          ((positiveUnitTest_contDiff.differentiable (by simp) y).hasDerivAt.const_mul (∫ t, φ t))).deriv
    rw [he'] at hz
    have hφdi := integrable_positive_test_smul hf
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
      (fun _ h => real_deriv_support_height_interval φ hcut h)
    have hi : Integrable (fun y => ((∫ t, φ t) * deriv positiveUnitTest y) • f y) := by
      simpa only [Pi.smul_apply, mul_smul] using! hηdi.smul (∫ t, φ t)
    simp only [sub_smul] at hz
    rw [integral_sub hφdi hi] at hz
    simp only [mul_smul] at hz
    rw [integral_smul] at hz
    exact sub_eq_zero.mp hz
  have hc : LocallyIntegrableOn (fun y => f y + (y : ℝ) • D) (Ioi 0) :=
    hf.add ((continuous_id.smul continuous_const).locallyIntegrable.locallyIntegrableOn (Ioi 0))
  obtain ⟨A, hA⟩ := ae_eq_const_of_weak_deriv_zero_positive hc (fun φ hφ hcut => by
    obtain ⟨b, B, hb, hcut⟩ := hcut
    have hφdi := integrable_positive_test_smul hf
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hb
      (fun _ h => real_deriv_support_height_interval φ hcut h)
    have hi : Integrable (fun y => (deriv φ y * y) • D) := by
      have hh : HasCompactSupport φ := by
        apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
        intro y hy
        by_contra hn
        exact hy (hcut y hn)
      exact (((contDiff_infty_iff_deriv.mp hφ).2.continuous.mul continuous_id).integrable_of_hasCompactSupport
        hh.deriv.mul_right).smul_const D
    simp only [smul_add, smul_smul]
    rw [integral_add hφdi hi, integral_smul_const,
      hfirst φ hφ ⟨b, B, hb, hcut⟩]
    have hI : (∫ y, deriv φ y * y) = -(∫ y, φ y) := by
      simpa only [mul_comm] using integral_id_mul_deriv_positive hφ hb hcut
    rw [hI, neg_smul]
    exact add_neg_cancel _)
  refine ⟨A, -D, ?_⟩
  filter_upwards [hA] with y hy hypos
  have hh := hy hypos
  simp only [Complex.real_smul] at hh
  linear_combination hh

end

end Erdos287.MaassPoincare
