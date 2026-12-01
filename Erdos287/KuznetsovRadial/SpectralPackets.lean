module

public import Erdos287.MaassPoincare.SurfaceSpectral
public import Erdos287.MaassPoincare.WeakFourierODE
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every bounded Borel spectral operator commutes with the genuine resolvent. -/
theorem boundedBorelCalculus_resolvent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f (R u) = R (boundedBorelCalculus R hR f u) := by
  simpa only [cfcHom_id] using boundedBorelCalculus_cfc_apply R hR f
    ((ContinuousMap.id ℝ).restrict (spectrum ℝ R)) u

/-- A bounded operator commuting with the resolvent intertwines the concrete dominating
cyclic representations. -/
theorem dominatingOrbit_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hTu : scalarMeasure R hR (T u) ≤ ν) :
    dominatingOrbit R hR (T u) hTu =
      (T.restrictScalars ℝ).comp (dominatingOrbit R hR u hu) := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (T u) hTu : Lp ℝ 2 ν → H) =
      (fun f => T (dominatingOrbit R hR u hu f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (T u) hTu).continuous
    · exact T.continuous.comp (dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      have hm : cfcHom hR f * T = T * cfcHom hR f :=
        (hR.commute_cfcHom hR hRT f).eq
      exact congrArg (fun S : H →L[ℂ] H => S u) hm
  exact congrFun heq

/-- Every bounded operator commuting with the true resolvent commutes with its full bounded
Borel calculus, obtained by scalar `L²` density. -/
theorem boundedBorelCalculus_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f (T u) = T (boundedBorelCalculus R hR f u) := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (T u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hTu : scalarMeasure R hR (T u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun S : Lp ℝ 2 ν →L[ℝ] H => S ((f.memLp ν).toLp f))
    (dominatingOrbit_commuting R hR T hRT u hu hTu)
  simp only [ContinuousLinearMap.comp_apply, dominatingOrbit_bounded] at he
  exact he

/-- Resolvent commutation gives commutation with every actual spectral projection. -/
theorem realProjection_commuting (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hRT : Commute R T) (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    realProjection R hR B hB (T u) = T (realProjection R hR B hB u) := by
  exact boundedBorelCalculus_commuting R hR T hRT
    (.indicator (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)) u

/-- Multiplication by the spectral parameter is the actual resolvent equation, including
continuous scalar spectral measure. -/
theorem spectral_parameter_resolvent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (f g : BoundedBorelFunction ℝ)
    (hfg : ∀ r, g r = r * f r) (u : H) :
    R (realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction g) u) =
      realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction f) u -
        R (realBoundedBorelCalculus R hR (MaassPoincare.surfaceParameterFunction f) u) := by
  let μ := scalarMeasure R hR u
  let c : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  let F := (MaassPoincare.surfaceParameterFunction f).restrictSpectrum R
  let G := (MaassPoincare.surfaceParameterFunction g).restrictSpectrum R
  let fLp : Lp ℝ 2 μ := (F.memLp μ).toLp F
  let gLp : Lp ℝ 2 μ := (G.memLp μ).toLp G
  have hmul : continuousMultiplier μ c gLp = fLp - continuousMultiplier μ c fLp := by
    apply Lp.ext
    filter_upwards [continuousMultiplier_coeFn μ c gLp,
      continuousMultiplier_coeFn μ c fLp, (F.memLp μ).coeFn_toLp,
      (G.memLp μ).coeFn_toLp, Lp.coeFn_sub fLp (continuousMultiplier μ c fLp),
      scalarMeasure_ae_ne_zero R hR hinj u] with t hG hF hf hg hsub ht
    rw [hG, hsub]
    dsimp only [Pi.sub_apply]
    rw [hF, show fLp t = F t from hf, show gLp t = G t from hg]
    change (t : ℝ) * g (operatorParameter t) = f (operatorParameter t) -
      (t : ℝ) * f (operatorParameter t)
    rw [hfg]
    unfold operatorParameter
    field_simp [ht]
  have hi := congrArg (cyclicIsometry R hR u) hmul
  rw [map_sub, cyclicIsometry_multiplier, cyclicIsometry_multiplier, cfcHom_id] at hi
  exact hi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A bounded Borel packet with bounded first spectral moment belongs to the actual unbounded
operator domain; its operator image is its first-moment packet. -/
theorem spectral_packet_graph (D : HilbertResolvent.EnergyEmbedding H V)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r) (u : H) :
    (realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
        (surfaceParameterFunction f) u,
      realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
        (surfaceParameterFunction g) u) ∈ D.operator.graph := by
  let F := realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
    (surfaceParameterFunction f) u
  let G := realBoundedBorelCalculus D.resolvent D.resolvent_isSelfAdjoint
    (surfaceParameterFunction g) u
  have hR : D.resolvent G = F - D.resolvent F :=
    spectral_parameter_resolvent D.resolvent D.resolvent_isSelfAdjoint D.resolvent_injective f g hfg u
  have hRF : D.resolvent (F + G) = F := by rw [map_add, hR]; abel
  have hdom : F ∈ D.operator.domain := ⟨F + G, hRF⟩
  apply (LinearPMap.image_iff hdom).mp
  apply D.resolvent_injective
  have hc := D.operator_coordinates ⟨F, hdom⟩
  change D.resolvent (D.operator ⟨F, hdom⟩ + F) = F at hc
  rw [map_add] at hc
  change D.resolvent G = D.resolvent (D.operator ⟨F, hdom⟩)
  rw [hR]
  exact (eq_sub_iff_add_eq.mpr hc).symm

end Abstract

/-- Actual surface Borel packets preserve every bounded reducing operator of the genuine
surface resolvent. -/
theorem surfaceBorelCalculus_commuting {N : ℕ} (hN : 0 < N)
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N))
    (hRT : Commute (surfaceResolvent hN) T) (f : BoundedBorelFunction ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN f (T u) = T (surfaceBorelCalculus hN f u) :=
  boundedBorelCalculus_commuting _ _ T hRT _ u

/-- The full actual surface PVM preserves every bounded reducing operator of the genuine
surface resolvent. -/
theorem surfaceSpectralProjection_commuting {N : ℕ} (hN : 0 < N)
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N))
    (hRT : Commute (surfaceResolvent hN) T) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (T u) = T (surfaceSpectralProjection hN B hB u) :=
  realProjection_commuting _ _ T hRT (operatorParameter ⁻¹' B)
    (hB.preimage operatorParameter_measurable) u

/-- The concrete characteristic function of a bounded nonnegative spectral band. -/
def spectralBand (T : ℝ) : BoundedBorelFunction ℝ :=
  .indicator (Icc 0 T) measurableSet_Icc

/-- The concrete first spectral moment on the same band. -/
def spectralBandMoment (T : ℝ) : BoundedBorelFunction ℝ where
  toFun := (Icc 0 T).indicator (fun r => r)
  measurable := measurable_id.indicator measurableSet_Icc
  bound := Real.nnabs T
  norm_le r := by
    by_cases hr : r ∈ Icc 0 T
    · simp only [Set.indicator_of_mem hr, Real.coe_nnabs, Real.norm_eq_abs]
      exact (abs_of_nonneg hr.1).symm ▸ (hr.2.trans (le_abs_self T))
    · simp only [Set.indicator_of_notMem hr, norm_zero]
      exact (Real.nnabs T).property

lemma spectralBandMoment_eq (T r : ℝ) : spectralBandMoment T r = r * spectralBand T r := by
  by_cases hr : r ∈ Icc 0 T <;> simp [spectralBandMoment, spectralBand,
    BoundedBorelFunction.indicator, Set.indicator, hr]

/-- Spectral packets of the actual surface Laplacian have their genuine first-moment output. -/
theorem surface_packet_graph {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceBorelCalculus hN f u, surfaceBorelCalculus hN g u) ∈ (surfaceLaplacian hN).graph :=
  spectral_packet_graph (surfaceEnergyEmbedding hN) f g hfg u

/-- Every genuine domain vector satisfies the inhomogeneous compact-height Fourier identity.
The right side is the actual Fourier coefficient of its Laplacian. -/
theorem surface_domain_height_test {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient (surfaceL2Lift u.val) n y))) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y)) := by
  have hg := poincare_mem_surfaceLaplacian_graph hN n hφ hb hcut
  have hp := LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨_, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN n hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [hAp] at hh
  change inner ℂ (surfaceLaplacian hN u) (poincareL2 hN n hφ.continuous hb hcut) =
    inner ℂ u.val (poincareL2 hN n (laplacianHeight_contDiff n hφ).continuous hb
      (fun _ hy => laplacianHeight_support n φ hcut hy)) at hh
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN _ n hφ.continuous hb hcut,
    SpectralProbe.surfaceL2_inner_poincare_eq_height hN _ n
      (laplacianHeight_contDiff n hφ).continuous hb
      (fun _ hy => laplacianHeight_support n φ hcut hy)] at hh
  exact hh.symm

/-- The distributional Fourier equation of an arbitrary actual Laplacian-domain vector,
with its genuine Laplacian as the inhomogeneous source. -/
theorem surface_domain_fourier_weakODE {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
      ∫ y : ℝ, φ y •
        (((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) *
            heightFourierCoefficient (surfaceL2Lift u.val) n y -
          (1 / y ^ 2 : ℝ) •
            heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y) := by
  let c := heightFourierCoefficient (surfaceL2Lift u.val) n
  let d := heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let Φ : ℝ → ℂ := fun y => (φ y : ℂ)
  have hΦ : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, Φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hi0 : IntegrableOn (fun y => ((k : ℂ) * Φ y) * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (continuous_const.mul hΦ.continuous).continuousOn
      (fun y hy => hΦcut y (right_ne_zero_of_mul hy))
  have hi2 : IntegrableOn (fun y => iteratedDeriv 2 Φ y * conj (c y)) (Ioi (0 : ℝ)) :=
    integrable_liftFourier_height_product hN u.val n hb
      (contDiff_iteratedDeriv_two hΦ).continuous.continuousOn
      (fun _ hy => secondDeriv_support_height_interval Φ hΦcut hy)
  have hiD : IntegrableOn (fun y => (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y)) (Ioi (0 : ℝ)) := by
    have hq : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Icc b B) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1)))
    exact integrable_liftFourier_height_product hN (surfaceLaplacian hN u) n hb
      ((Complex.continuous_ofReal.comp_continuousOn hq).mul hΦ.continuous.continuousOn)
      (fun y hy => hΦcut y (right_ne_zero_of_mul hy))
  have hL : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n Φ y * conj (c y))) =
      (∫ y in Ioi (0 : ℝ), ((k : ℂ) * Φ y) * conj (c y)) -
        ∫ y in Ioi (0 : ℝ), iteratedDeriv 2 Φ y * conj (c y) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, k]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  have hR : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (Φ y * conj (d y))) =
      ∫ y in Ioi (0 : ℝ), (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Complex.real_smul]
    ring
  have hh := surface_domain_height_test hN u n hΦ hb hΦcut
  change (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (laplacianHeight n Φ y * conj (c y))) =
    ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (Φ y * conj (d y)) at hh
  rw [hL, hR] at hh
  have hc : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 Φ y * conj (c y)) =
      ∫ y in Ioi (0 : ℝ), ((k : ℂ) * Φ y) * conj (c y) -
        (((1 / y ^ 2 : ℝ) : ℂ) * Φ y) * conj (d y) := by
    rw [integral_sub hi0 hiD]
    linear_combination -hh
  dsimp only [Φ] at hc
  simp_rw [iteratedDeriv_two_ofReal hφ] at hc
  have ht := congrArg (starRingEnd ℂ) hc
  rw [← integral_conj, ← integral_conj] at ht
  simp only [map_sub, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at ht
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y • c y) =
      ∫ y in Ioi (0 : ℝ), φ y • ((k : ℂ) * c y - (1 / y ^ 2 : ℝ) • d y) := by
    simpa only [Φ, Complex.real_smul, mul_sub, mul_left_comm, mul_assoc] using ht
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

/-- Actual Fourier coefficients of arbitrary finite-energy spectral packets satisfy the radial
weak equation with the true first-moment packet on its right side. -/
theorem surface_packet_height_test {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj
        (heightFourierCoefficient (surfaceL2Lift (surfaceBorelCalculus hN f u)) n y))) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj
          (heightFourierCoefficient (surfaceL2Lift (surfaceBorelCalculus hN g u)) n y)) := by
  have hg := surface_packet_graph hN f g hfg u
  have hu := LinearPMap.mem_domain_of_mem_graph hg
  have hAu := ((LinearPMap.image_iff hu).mpr hg).symm
  have hh := surface_domain_height_test hN ⟨_, hu⟩ n hφ hb hcut
  rwa [hAu] at hh

/-- The actual surface matrix spectral measure satisfies the radial Sturm–Liouville equation
in weak form. The function `g` is precisely `r ↦ r * f r`, and both are bounded. -/
theorem surface_matrix_radial_test {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, g r = r * f r)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceMatrixSpectralIntegral hN f u (laplacianSeedL2 hN n hφ hb hcut) =
      surfaceMatrixSpectralIntegral hN g u (poincareL2 hN n hφ.continuous hb hcut) := by
  rw [← surfaceBorelCalculus_pairing, ← surfaceBorelCalculus_pairing]
  have hf : IsSelfAdjoint (surfaceBorelCalculus hN f) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  have hgs : IsSelfAdjoint (surfaceBorelCalculus hN g) :=
    boundedBorelCalculus_isSelfAdjoint _ _ _
  have hF := hf.isSymmetric u (laplacianSeedL2 hN n hφ hb hcut)
  have hG := hgs.isSymmetric u (poincareL2 hN n hφ.continuous hb hcut)
  change inner ℂ (surfaceBorelCalculus hN f u) _ =
    inner ℂ u (surfaceBorelCalculus hN f _) at hF
  change inner ℂ (surfaceBorelCalculus hN g u) _ =
    inner ℂ u (surfaceBorelCalculus hN g _) at hG
  rw [← hF, ← hG]
  have hg := surface_packet_graph hN f g hfg u
  have hu := LinearPMap.mem_domain_of_mem_graph hg
  let v : (surfaceLaplacian hN).domain := ⟨_, hu⟩
  have hAv : surfaceLaplacian hN v = surfaceBorelCalculus hN g u :=
    ((LinearPMap.image_iff hu).mpr hg).symm
  have hpgraph := poincare_mem_surfaceLaplacian_graph hN n hφ hb hcut
  have hp := LinearPMap.mem_domain_of_mem_graph hpgraph
  let p : (surfaceLaplacian hN).domain := ⟨_, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN n hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hpgraph).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint v p
  change inner ℂ (surfaceLaplacian hN v) p.val = inner ℂ v.val (surfaceLaplacian hN p) at hh
  rw [hAv, hAp] at hh
  exact hh.symm

/-- The concrete band packet is the existing actual surface PVM projection. -/
lemma surfaceBorelCalculus_band {N : ℕ} (hN : 0 < N) (T : ℝ) :
    surfaceBorelCalculus hN (spectralBand T) =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  rfl

/-- Every actual bounded spectral projection has a genuine Laplacian graph, including the
continuous spectral subspace. -/
theorem surface_band_graph {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u,
      surfaceBorelCalculus hN (spectralBandMoment T) u) ∈ (surfaceLaplacian hN).graph := by
  rw [← surfaceBorelCalculus_band]
  exact surface_packet_graph hN (spectralBand T) (spectralBandMoment T)
    (spectralBandMoment_eq T) u

end Erdos287.KuznetsovRadial
