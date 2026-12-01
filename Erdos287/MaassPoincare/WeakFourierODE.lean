module

public import Erdos287.MaassPoincare.SurfaceFriedrichs
public import Erdos287.MaassPoincare.LiftFourierL2
public import Erdos287.SpectralProbe.LpPairing
public import Erdos287.MaassPoincare.FourierODE.IntegralRegularity

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integrable_liftFourier_height_product {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {ψ : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hψ : ContinuousOn ψ (Icc b B)) (hcut : ∀ y, ψ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => ψ y * conj (heightFourierCoefficient (surfaceL2Lift u) n y)) (Ioi (0 : ℝ)) := by
  have hc : IntegrableOn (heightFourierCoefficient (surfaceL2Lift u) n) (Icc b B) :=
    (surfaceL2Lift_fourier_memLp_interval hN u n hb).integrable (by norm_num)
  have hcstar : IntegrableOn (fun y => conj (heightFourierCoefficient (surfaceL2Lift u) n y)) (Icc b B) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hc
  have hh := IntegrableOn.continuousOn_mul hψ hcstar isCompact_Icc
  apply hh.of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro y ⟨_, hy⟩
  have hzero : ψ y = 0 := by
    by_contra hn
    exact hy (hcut y hn)
  simp only [hzero, zero_mul]

/-- The actual self-adjoint surface eigen-equation tested against a genuine smooth compact-height
Poincaré vector, with the exact differential transformed-seed output. -/
lemma surfaceEigenvector_poincare_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ u.val (laplacianSeedL2 hN n hφ hb hcut) =
      (r : ℂ) * inner ℂ u.val (poincareL2 hN n hφ.continuous hb hcut) := by
  have hg := poincare_mem_surfaceLaplacian_graph hN n hφ hb hcut
  have hp : poincareL2 hN n hφ.continuous hb hcut ∈ (surfaceLaplacian hN).domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨poincareL2 hN n hφ.continuous hb hcut, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN n hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [heig, hAp, inner_smul_left] at hh
  simpa only [Complex.conj_ofReal] using hh.symm

/-- Every actual surface `L²` eigenvector satisfies the genuine compact-height weak Fourier
Sturm–Liouville identity, with no smoothness hypothesis on the vector or its lift. -/
lemma surfaceEigenvector_height_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y))) =
      (r : ℂ) * ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y)) := by
  have hh := surfaceEigenvector_poincare_test hN u r heig n hφ hb hcut
  change inner ℂ u.val (poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy)) = _ at hh
  rwa [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u.val n
      (laplacianHeight_contDiff n hφ).continuous hb (fun _ hy => laplacianHeight_support n φ hcut hy),
    SpectralProbe.surfaceL2_inner_poincare_eq_height hN u.val n hφ.continuous hb hcut] at hh

/-- The standard genuine one-dimensional weak Fourier ODE of an actual surface eigenvector,
written against arbitrary complex smooth compact-positive-height test functions. -/
lemma surfaceEigenvector_fourier_weakODE_conj {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
      conj (heightFourierCoefficient (surfaceL2Lift u.val) n y)) =
      ∫ y in Ioi (0 : ℝ),
        ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * φ y) *
          conj (heightFourierCoefficient (surfaceL2Lift u.val) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  have hi0 : IntegrableOn (fun y => ((k : ℂ) * φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (continuous_const.mul hφ.continuous).continuousOn
      (fun y hy => hcut y (right_ne_zero_of_mul hy))
  have hi2 : IntegrableOn (fun y => iteratedDeriv 2 φ y * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (contDiff_iteratedDeriv_two hφ).continuous.continuousOn
      (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have hquot : ContinuousOn (fun y : ℝ => r / y ^ 2) (Icc b B) := by
    apply continuousOn_const.div (continuous_id.pow 2).continuousOn
    intro y hy
    exact pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1))
  have hir : IntegrableOn (fun y => (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      ((Complex.continuous_ofReal.comp_continuousOn hquot).mul hφ.continuous.continuousOn)
      (fun y hy => hcut y (right_ne_zero_of_mul hy))
  have heL : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y))) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * φ y) * conj (c y)) -
        (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (c y)) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y)) = _
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, k]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  have heR : (r : ℂ) * (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (c y))) =
      ∫ y in Ioi (0 : ℝ), (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  have hh := surfaceEigenvector_height_test hN u r heig n hφ hb hcut
  change (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (c y))) = _ at hh
  rw [heL, heR] at hh
  have htarget : (∫ y in Ioi (0 : ℝ),
        ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * φ y) * conj (c y)) -
        (∫ y in Ioi (0 : ℝ), (((r / y ^ 2 : ℝ) : ℂ) * φ y) * conj (c y)) := by
    rw [← integral_sub hi0 hir]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.ofReal_sub, k]
    ring
  rw [htarget]
  linear_combination -hh

lemma iteratedDeriv_two_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => (φ x : ℂ)) y = ((iteratedDeriv 2 φ y : ℝ) : ℂ) := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hd : deriv (fun x : ℝ => (φ x : ℂ)) = fun x => ((deriv φ x : ℝ) : ℂ) := by
    funext x
    exact ((hφ.differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv
  have hreal : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [iteratedDeriv_two_eq, hd, hreal]
  exact ((hdφ.differentiable (by simp) y).hasDerivAt.ofReal_comp).deriv

/-- The actual measurable Fourier coefficient of a genuine surface eigenvector satisfies the
standard distribution ODE against every real smooth compact-positive-height test function. -/
lemma surfaceEigenvector_fourier_weakODE {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
      ∫ y : ℝ, φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) *
          heightFourierCoefficient (surfaceL2Lift u.val) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, (φ y : ℂ) ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    exact hcut y (Complex.ofReal_ne_zero.mp hy)
  have hh := surfaceEigenvector_fourier_weakODE_conj hN u r heig n hΦ hb hΦcut
  simp_rw [iteratedDeriv_two_ofReal hφ] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  rw [← integral_conj, ← integral_conj] at hc
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y • c y) =
      ∫ y in Ioi (0 : ℝ), φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) * c y) := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), ((iteratedDeriv 2 φ y : ℝ) : ℂ) * c y := by
        simp only [Complex.real_smul]
      _ = ∫ y in Ioi (0 : ℝ),
          ((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * (φ y : ℂ)) * c y := hc
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [Complex.real_smul]
        ring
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

/-- Every genuine `L²` eigenvector of the actual self-adjoint surface Laplacian has genuine `C²`
horocycle Fourier representatives solving the exact scalar differential equation. -/
lemma surfaceEigenvector_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ))) * c y := by
  have hV : ContinuousOn (fun y : ℝ =>
      (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)))) (Ioi (0 : ℝ)) := by
    have hquot : ContinuousOn (fun y : ℝ => r / y ^ 2) (Ioi (0 : ℝ)) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hquot)
  apply exists_contDiff_two_rep_of_weak_ode
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n) hV
  intro φ hφ hcut
  obtain ⟨b, B, hb, hcut⟩ := hcut
  exact surfaceEigenvector_fourier_weakODE hN u r heig n hφ hb hcut

end Erdos287.MaassPoincare
