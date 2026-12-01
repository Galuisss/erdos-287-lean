module

public import Erdos287.MaassPoincare.CuspTransport.SeedCover
public import Erdos287.MaassPoincare.PeriodizationEnergy

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

/-- A true compact-height periodic seed obtained by dividing by a nonvanishing zero-mode
Poincaré denominator on the support of the actual automorphic function. -/
def normalizedSeed {N : ℕ} (F : smoothL2Domain N) (χ : ℝ → ℝ) (z : UpperHalfPlane) : ℂ :=
  seed 0 (fun y => (χ y : ℂ)) z * F.val z / series N 0 (fun y => (χ y : ℂ)) z

lemma normalizedSeed_heightSupport {N : ℕ} (F : smoothL2Domain N) {χ : ℝ → ℝ}
    {a A : ℝ} (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A) :
    ∀ z, normalizedSeed F χ z ≠ 0 → a ≤ z.im ∧ z.im ≤ A := by
  intro z hz
  apply hcut z.im
  intro hzero
  apply hz
  simp only [normalizedSeed, seed, hzero, Complex.ofReal_zero, zero_mul, zero_div]

lemma normalizedSeed_periodic {N : ℕ} (F : smoothL2Domain N) (χ : ℝ → ℝ) (k : ℤ) (z : UpperHalfPlane) :
    normalizedSeed F χ ((k : ℝ) +ᵥ z) = normalizedSeed F χ z := by
  have hF := invariant_gamma_of_effective F.property.1 (translation N k) z
  have hS := series_invariant 0 (fun y => (χ y : ℂ)) (translation N k) z
  have hact : (translation N k).val • z = (k : ℝ) +ᵥ z := UpperHalfPlane.modular_T_zpow_smul z k
  rw [hact] at hF hS
  rw [normalizedSeed, seed_translate, hF, hS]
  rfl

lemma normalizedSeed_coordinateSmooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    CoordinateSmooth (normalizedSeed F χ) := by
  let φ : ℝ → ℂ := fun y => (χ y : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hχ
  have hφcut : ∀ y, φ y ≠ 0 → a ≤ y := fun y hy => (hcut y (Complex.ofReal_ne_zero.mp hy)).1
  have hSs : CoordinateSmooth (series N 0 φ) :=
    fun z => series_coordinate_contDiffAt hN 0 hφ ha hφcut z.im_pos
  intro z
  by_cases hS : series N 0 φ z = 0
  · apply contDiffAt_const.congr_of_eventuallyEq
    have hcont : ContinuousAt (fun w : ℂ => (series N 0 φ (UpperHalfPlane.ofComplex w)).re) (z : ℂ) :=
      Complex.continuous_re.continuousAt.comp (hSs z).continuousAt
    have hlt : (series N 0 φ (UpperHalfPlane.ofComplex (z : ℂ))).re < 1 := by
      rw [UpperHalfPlane.ofComplex_apply, hS, Complex.zero_re]
      norm_num
    filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with w hw
    change normalizedSeed F χ (UpperHalfPlane.ofComplex w) = 0
    have hF0 : F.val (UpperHalfPlane.ofComplex w) = 0 := by
      by_contra hn
      exact (not_le_of_gt hw) (hcover _ hn)
    simp only [normalizedSeed, hF0, mul_zero, zero_div]
  · have hden : series N 0 φ (UpperHalfPlane.ofComplex (z : ℂ)) ≠ 0 := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hS
    change ContDiffAt ℝ ∞ (fun w : ℂ => seed 0 φ (UpperHalfPlane.ofComplex w) *
      F.val (UpperHalfPlane.ofComplex w) / series N 0 φ (UpperHalfPlane.ofComplex w)) (z : ℂ)
    have hnum : ContDiffAt ℝ ∞ (fun w : ℂ => seed 0 φ (UpperHalfPlane.ofComplex w) *
        F.val (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
      (seed_coordinate_contDiffAt 0 hφ z).mul (F.property.2.1 z)
    simpa only [div_eq_mul_inv, Pi.inv_apply] using! hnum.mul ((hSs z).inv hden)

/-- The normalized seed periodizes exactly to the given genuine automorphic function. -/
lemma periodization_normalizedSeed {N : ℕ} (_hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} {a A : ℝ} (_ha : 0 < a)
    (_hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    PoincareBound.periodization N (normalizedSeed F χ) = F.val := by
  funext z
  let S := series N 0 (fun y => (χ y : ℂ)) z
  have hFq (q : CuspCoset N) : F.val (cuspRepresentative q • z) = F.val z := by
    rw [cuspRepresentative_smul]
    exact invariant_gamma_of_effective F.property.1 (representative q) z
  have hSq (q : CuspCoset N) : series N 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) = S := by
    rw [cuspRepresentative_smul]
    exact series_invariant 0 (fun y => (χ y : ℂ)) (representative q) z
  have hterm (q : CuspCoset N) : seed 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) =
      term 0 (fun y => (χ y : ℂ)) q z := by
    rw [term_representative, cuspRepresentative_smul]
  have he : PoincareBound.periodization N (normalizedSeed F χ) z = S * (F.val z / S) := by
    change (∑' q : CuspCoset N,
      seed 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) * F.val (cuspRepresentative q • z) /
        series N 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z)) = _
    simp_rw [hFq, hSq, mul_div_assoc, hterm]
    rw [tsum_mul_right]
    rfl
  rw [he]
  by_cases hF : F.val z = 0
  · rw [hF, zero_div, mul_zero]
  · have hS : S ≠ 0 := by
      intro hs
      have hh := hcover z hF
      change 1 ≤ S.re at hh
      rw [hs, Complex.zero_re] at hh
      norm_num at hh
    field_simp

/-- The exact normalized-seed representation places the actual function in the original form
completion, with its concrete value-and-gradient jet. -/
lemma exists_formLift_of_periodic_denominator {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    ∃ (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN), (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      FormJet.completionJet hN v = FormJet.jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let G := normalizedSeed F χ
  have hG := normalizedSeed_coordinateSmooth hN F hχ ha hcut hcover
  have hGc := normalizedSeed_heightSupport F hcut
  let PF := PeriodizationEnergy.smoothPeriodization hN hG (normalizedSeed_periodic F χ) ha hGc
  have he : PF = F := by
    apply Subtype.ext
    exact periodization_normalizedSeed hN F ha hcut hcover
  have hE := PeriodizationEnergy.smoothPeriodization_finite_energy hN hG (normalizedSeed_periodic F χ) ha hGc
  obtain ⟨v, hv, hj, hn⟩ := PeriodizationEnergy.smoothPeriodization_mem_formDomain hN hG ha hGc (normalizedSeed_periodic F χ)
  change IntegrableOn (PeriodizationEnergy.energy PF.val) (congruenceDomain N) at hE
  change (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N PF at hv
  change FormJet.completionJet hN v = FormJet.jet PF hE at hj
  change ‖v‖ ^ 2 = ‖smoothL2Embedding N PF‖ ^ 2 + ∫ z in congruenceDomain N, PeriodizationEnergy.energy PF.val z at hn
  have hEF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) := by
    simpa only [he] using! hE
  refine ⟨hEF, v, ?_, ?_, ?_⟩
  · simpa only [he] using! hv
  · exact hj.trans (FormJet.jet_congr he hE hEF)
  · simpa only [he] using! hn

end

end Erdos287.MaassPoincare.CuspTransport
