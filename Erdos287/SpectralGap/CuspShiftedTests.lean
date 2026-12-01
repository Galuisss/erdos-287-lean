module

public import Erdos287.SpectralGap.CuspTestGraph
public import Erdos287.SpectralGap.MeasurableCuspFourier
public import Erdos287.MaassPoincare.ZeroMode.TestEquation

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma inner_compactCuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a)
    (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  rw [inner_cuspHeightTest]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun y hy => hb.trans_le hy)
  intro y hy
  have hφ0 : φ y = 0 := by
    by_contra hn
    exact hy.2 (hba.trans (hcut y hn).1)
  simp only [hφ0, zero_mul, smul_zero]

def CuspShiftedTestEquation {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) : Prop :=
  ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (a A : ℝ) (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A),
    inner ℂ u (cuspHeightTest hN g (half_pos ha) (laplacianHeight 0 φ)
      (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
        (fun y hy => laplacianHeight_support 0 φ hcut hy) (a / 2))) =
      -inner ℂ u (cuspHeightTest hN g (half_pos ha) φ
        (compactHeight_memLp_strip hφ.continuous ha hcut (a / 2)))

/-- The original resolvent satisfies the genuine shifted zero-mode test equation in every
actual normalized cusp coordinate. -/
theorem surfaceResolvent_cuspShiftedTest {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ allCuspSurfaceSpace hN) (g : SL(2, ℤ)) :
    CuspShiftedTestEquation hN g (surfaceResolvent hN f) := by
  intro φ hφ a A ha hcut
  have hba : a / 2 ≤ a := by linarith
  let Q := cuspHeightTest hN g (half_pos ha) φ (compactHeight_memLp_strip hφ.continuous ha hcut (a / 2))
  let QL := cuspHeightTest hN g (half_pos ha) (laplacianHeight 0 φ)
    (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
      (fun y hy => laplacianHeight_support 0 φ hcut hy) (a / 2))
  have hg : (Q, QL) ∈ (surfaceLaplacian hN).graph :=
    compactCuspHeightTest_laplacian_graph hN g hφ ha hcut (half_pos ha) hba
  have hp := LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨Q, hp⟩
  let u : (surfaceLaplacian hN).domain := ⟨surfaceResolvent hN f, ⟨f, rfl⟩⟩
  have hAu : surfaceLaplacian hN u = f - surfaceResolvent hN f :=
    (surfaceEnergyEmbedding hN).operator_resolvent f
  have hAp : surfaceLaplacian hN p = QL := ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) Q = inner ℂ (surfaceResolvent hN f) (surfaceLaplacian hN p) at hh
  rw [hAu, hAp, inner_sub_left] at hh
  have hfQ : inner ℂ f Q = 0 := by
    rw [allCuspSurfaceSpace_eq_heightTests_orthogonal] at hf
    exact (Submodule.mem_orthogonal' _ _).mp hf _
      (Submodule.subset_span ⟨g, a / 2, half_pos ha, φ, hφ.continuous.measurable, _, rfl⟩)
  rw [hfQ, zero_sub] at hh
  exact hh.symm

lemma cusp_weakODE_conj_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
      conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  have hh := htest φ hφ b B hb hcut
  rw [inner_compactCuspHeightTest hN g (laplacianHeight_contDiff 0 hφ) hb
      (fun y hy => laplacianHeight_support 0 φ hcut hy) (half_pos hb) (by linarith),
    inner_compactCuspHeightTest hN g hφ hb hcut (half_pos hb) (by linarith)] at hh
  have hleft : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y))) =
      -(∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
        conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, zero_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hy)]
  rw [hleft] at hh
  exact neg_injective hh

lemma cusp_weakODE_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) =
      ∫ y : ℝ, φ y • (((1 / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) := by
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, (φ y : ℂ) ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hh := cusp_weakODE_conj_of_shifted_test hN g u htest hΦ hb hΦcut
  simp_rw [iteratedDeriv_two_ofReal hφ] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  rw [← integral_conj, ← integral_conj] at hc
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y •
      heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) =
      ∫ y in Ioi (0 : ℝ), φ y • (((1 / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) := by
    simp only [Complex.real_smul]
    exact hc.trans (setIntegral_congr_fun measurableSet_Ioi (fun y _ => by ring))
  have hdercut : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
    exact real_deriv_support_height_interval (deriv φ)
      (fun _ h => real_deriv_support_height_interval φ hcut h) hy
  rw [setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hdercut y (left_ne_zero_of_smul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))] at hp
  exact hp

end

end Erdos287.SpectralGap
