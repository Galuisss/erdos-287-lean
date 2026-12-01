module

public import Erdos287.MaassPoincare.WeakFourierODE
public import Erdos287.MaassPoincare.LiftFourierTail

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

/-- The genuine zero-mode test equation for the shifted differential operator `A+I`. -/
def ShiftedTestEquation {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : Prop :=
  ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B),
    inner ℂ u (laplacianSeedL2 hN 0 hφ hb hcut) =
      -inner ℂ u (poincareL2 hN 0 hφ.continuous hb hcut)

lemma weakODE_conj_of_shifted_test {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (htest : ShiftedTestEquation hN u)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient (surfaceL2Lift u) 0 y)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient (surfaceL2Lift u) 0 y)) := by
  have hh := htest φ hφ b B hb hcut
  change inner ℂ u (poincareL2 hN 0 (laplacianHeight_contDiff 0 hφ).continuous hb
    (fun _ hy => laplacianHeight_support 0 φ hcut hy)) = _ at hh
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u 0
      (laplacianHeight_contDiff 0 hφ).continuous hb (fun _ hy => laplacianHeight_support 0 φ hcut hy),
    SpectralProbe.surfaceL2_inner_poincare_eq_height hN u 0 hφ.continuous hb hcut] at hh
  have hleft : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient (surfaceL2Lift u) 0 y))) =
      -(∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient (surfaceL2Lift u) 0 y)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, zero_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  rw [hleft] at hh
  exact neg_injective hh

lemma weakODE_of_shifted_test {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (htest : ShiftedTestEquation hN u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u) 0 y) =
      ∫ y : ℝ, φ y • (((1 / y ^ 2 : ℝ) : ℂ) * heightFourierCoefficient (surfaceL2Lift u) 0 y) := by
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, (φ y : ℂ) ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hh := weakODE_conj_of_shifted_test hN u htest hΦ hb hΦcut
  simp_rw [iteratedDeriv_two_ofReal hφ] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  rw [← integral_conj, ← integral_conj] at hc
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u) 0 y) =
      ∫ y in Ioi (0 : ℝ), φ y • (((1 / y ^ 2 : ℝ) : ℂ) * heightFourierCoefficient (surfaceL2Lift u) 0 y) := by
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

/-- The actual measurable zero Fourier coefficient of a shifted-test solution has a genuine `C²`
Euler representative; no smoothness of the surface lift is assumed. -/
lemma exists_regular_of_shifted_test {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (htest : ShiftedTestEquation hN u) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y = (((1 / y ^ 2 : ℝ) : ℂ)) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  have hV : ContinuousOn (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  obtain ⟨c, hc, hae, hode⟩ := exists_contDiff_two_rep_of_weak_ode
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u 0) hV (fun φ hφ hcut => by
      obtain ⟨b, B, hb, hcut⟩ := hcut
      exact weakODE_of_shifted_test hN u htest hφ hb hcut)
  refine ⟨c, hc, hae, hode, fun b hb => ?_⟩
  apply (surfaceL2Lift_fourier_integrable_quotient_sq hN u 0 hb).congr
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  rw [hy (hb.trans_le hyb)]

end Erdos287.MaassPoincare.ZeroMode
