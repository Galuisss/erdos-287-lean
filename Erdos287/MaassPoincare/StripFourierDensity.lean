module

public import Erdos287.MaassPoincare.StripFourierDensity.Approximation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

namespace Erdos287.MaassPoincare

open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace StripFourierDensity

/-- One fixed smooth cutoff for an entire family of finite Fourier approximants. -/
lemma exists_height_cutoff {b B : ℝ} (hb : 0 < b) :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧
      (∀ y, ‖χ y‖ ≤ 1) ∧
      (∀ y, χ y ≠ 0 → b / 4 ≤ y ∧ y ≤ 2 * max B b) ∧
      (∀ y, b ≤ y → y ≤ B → χ y = 1) := by
  let C := max B b
  have hbC : b ≤ C := le_max_right _ _
  let ψ : ContDiffBump C :=
    { rIn := C - b / 2
      rOut := C - b / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨fun y => (ψ y : ℂ), Complex.ofRealCLM.contDiff.comp ψ.contDiff, ?_, ?_, ?_⟩
  · intro y
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ψ.nonneg] using
      (ψ.le_one (x := y))
  · intro y hy
    have hn : ψ y ≠ 0 := by
      intro hz
      exact hy (by simp only [hz, Complex.ofReal_zero])
    have hh : |y - C| < C - b / 4 := by
      have hh : y ∈ Function.support ψ := hn
      rw [ψ.support_eq] at hh
      simpa only [Metric.mem_ball, Real.dist_eq, ψ] using hh
    have hh' := abs_lt.mp hh
    dsimp only [C] at *
    constructor <;> linarith
  · intro y hyb hyB
    have hyC : y ≤ C := hyB.trans (le_max_left _ _)
    have hyball : y ∈ Metric.closedBall C ψ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |y - C| ≤ C - b / 2
      rw [abs_le]
      constructor <;> linarith
    simp only [ψ.one_of_mem_closedBall hyball, Complex.ofReal_one]

lemma integral_strip_error_le {F G : UpperHalfPlane → ℂ}
    {b B δ : ℝ} (hb : 0 < b)
    (hFcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGcut : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (herr : ∀ z ∈ standardStrip, ‖F z - G z‖ ≤ δ) :
    (∫ z in standardStrip, ‖F z - G z‖ ^ 2) ≤
      δ ^ 2 * (volume : Measure UpperHalfPlane).real (standardStrip ∩ heightBox b B) := by
  let S := standardStrip ∩ heightBox b B
  have hS : MeasurableSet S :=
    measurableSet_standardStrip.inter (isCompact_heightBox hb B).measurableSet
  have hSfin : (volume : Measure UpperHalfPlane) S ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (isCompact_heightBox hb B).measure_lt_top)
  have he : (∫ z in standardStrip, ‖F z - G z‖ ^ 2) = ∫ z in S, ‖F z - G z‖ ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_standardStrip inter_subset_left
    rintro z ⟨hzstrip, hzS⟩
    have hzbox : z ∉ heightBox b B := fun hh => hzS ⟨hzstrip, hh⟩
    have hzheight : ¬ (b ≤ z.im ∧ z.im ≤ B) := by
      intro hh
      exact hzbox ⟨⟨hzstrip.1, hzstrip.2.le⟩, hh⟩
    have hFz : F z = 0 := by
      by_contra hn
      exact hzheight (hFcut z hn)
    have hGz : G z = 0 := by
      by_contra hn
      exact hzheight (hGcut z hn)
    simp only [hFz, hGz, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  rw [he]
  calc
    _ ≤ ∫ z in S, δ ^ 2 := by
      apply setIntegral_mono_of_nonneg
      · intro z hz
        exact sq_nonneg _
      · intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (herr z hz.1) 2
      · exact integrableOn_const hSfin
    _ = _ := by rw [setIntegral_const]; simp only [smul_eq_mul, mul_comm]; rfl

end StripFourierDensity

/-- Genuine finite integral-Fourier seeds with globally smooth compact-positive-height
coefficients approximate every continuous periodic compact-height function in true strip `L²`.
The common lower height `b / 4` is fixed before the error tolerance is chosen. -/
theorem exists_smooth_finite_seed_strip_approximation {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → ℝ → ℂ),
      (∀ n ∈ I, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n ∈ I, ∀ y, φ n y ≠ 0 → b / 4 ≤ y ∧ y ≤ 2 * max B b) ∧
      (∫ z in standardStrip,
        ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ^ 2) ≤ ε := by
  obtain ⟨χ, hχ, hχnorm, hχcut, hχone⟩ := StripFourierDensity.exists_height_cutoff (B := B) hb
  have hb' : 0 < b / 4 := by positivity
  let M := (volume : Measure UpperHalfPlane).real
    (standardStrip ∩ heightBox (b / 4) (2 * max B b))
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let δ := min 1 (ε / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (M + 1) ≤ ε := by
    calc
      _ ≤ (ε / (M + 1)) * (M + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε := div_mul_cancel₀ _ (by linarith)
  obtain ⟨I, φ, hφ, hφcut, hGcut, herr⟩ :=
    StripFourierDensity.exists_uniform_seedCombination hF hper hb' χ hχ hχnorm hχcut
      (fun z hz => hχone z.im (hcut z hz).1 (hcut z hz).2) hδ
  refine ⟨I, φ, hφ, hφcut, ?_⟩
  have hFcut : ∀ z, F z ≠ 0 → b / 4 ≤ z.im ∧ z.im ≤ 2 * max B b := by
    intro z hz
    have hh := hcut z hz
    have hB : B ≤ max B b := le_max_left _ _
    have hbm : b ≤ max B b := le_max_right _ _
    constructor <;> linarith
  have hi := StripFourierDensity.integral_strip_error_le hb' hFcut hGcut herr
  change (∫ z in standardStrip, ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ^ 2)
    ≤ δ ^ 2 * M at hi
  apply hi.trans
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  nlinarith

end

end Erdos287.MaassPoincare
