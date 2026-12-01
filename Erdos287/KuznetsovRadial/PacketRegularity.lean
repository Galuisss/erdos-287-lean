module

public import Erdos287.KuznetsovRadial.SpectralPackets
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

/-- A locally integrable distribution with locally integrable second derivative has a genuine
`C¹` representative, with its derivative given by an actual primitive. -/
theorem exists_contDiff_one_rep_of_weak_secondDeriv {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hg : LocallyIntegrableOn g (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • g y) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 1 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∃ C : ℂ, ∀ y, 0 < y → HasDerivAt r ((∫ t in (1 : ℝ)..y, g t) + C) y := by
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  let H : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, G t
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
  have hrd : ∀ y, 0 < y → HasDerivAt r (G y + B) y := by
    intro y hy
    have hh := ((positivePrimitive_hasDerivAt hGc hy).add_const A).add
      (Complex.ofRealCLM.hasDerivAt.mul_const B)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using! hh
  refine ⟨r, ?_, hr, B, hrd⟩
  have hdrc : ContinuousOn (deriv r) (Ioi 0) :=
    (hGc.add continuousOn_const).congr (fun y hy => (hrd y hy).deriv)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
  exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr hdrc⟩

/-- If the weak second derivative is continuous, the actual representative is `C²` and solves
the inhomogeneous differential equation at every positive height. -/
theorem exists_contDiff_two_rep_of_weak_secondDeriv {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • g y) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 2 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 r y = g y := by
  obtain ⟨r, hr, hfr, C, hrd⟩ := exists_contDiff_one_rep_of_weak_secondDeriv hf
    (hg.locallyIntegrableOn measurableSet_Ioi) hweak
  have hrdd : ∀ y, 0 < y → HasDerivAt (deriv r) (g y) y := by
    intro y hy
    have he : deriv r =ᶠ[𝓝 y] (fun x => (∫ t in (1 : ℝ)..x, g t) + C) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact (hrd x hx).deriv
    exact ((positivePrimitive_hasDerivAt hg hy).add_const C).congr_of_eventuallyEq he
  have hdrc : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    hg.congr (fun y hy => (hrdd y hy).deriv)
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrdd y hy).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hdrc⟩
  refine ⟨r, ?_, hfr, ?_⟩
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp, hdr1⟩
  · intro y hy
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using (hrdd y hy).deriv

/-- The actual radial source of a domain vector is locally integrable. -/
lemma surface_domain_fourier_source_locallyIntegrable {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) :
    LocallyIntegrableOn (fun y =>
      (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
          heightFourierCoefficient (surfaceL2Lift u.val) n y -
        (1 / y ^ 2 : ℝ) •
          heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y) (Ioi 0) := by
  apply LocallyIntegrableOn.sub
  · exact (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n).continuousOn_mul
      continuousOn_const isOpen_Ioi.isLocallyClosed
  · apply LocallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (surfaceL2Lift_fourier_locallyIntegrableOn hN (surfaceLaplacian hN u) n)
    · exact continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))

/-- Actual Fourier coefficients of every Laplacian-domain vector admit genuine `C¹` height
representatives, including arbitrary continuous-spectrum packets. -/
theorem surface_domain_fourier_exists_contDiff_one_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) := by
  obtain ⟨c, hc, hrep, _⟩ := exists_contDiff_one_rep_of_weak_secondDeriv
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n)
    (surface_domain_fourier_source_locallyIntegrable hN u n) (by
      intro φ hφ hcut
      obtain ⟨b, B, hb, hcut⟩ := hcut
      exact surface_domain_fourier_weakODE hN u n hφ hb hcut)
  exact ⟨c, hc, hrep⟩

/-- An actual vector in the second Laplacian domain has a `C²` Fourier representative satisfying
the genuine inhomogeneous radial equation with a `C¹` representative of its Laplacian. -/
theorem surface_secondDomain_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain)
    (hAu : surfaceLaplacian hN u ∈ (surfaceLaplacian hN).domain) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  obtain ⟨c, hc, hcrep⟩ := surface_domain_fourier_exists_contDiff_one_rep hN u n
  obtain ⟨d, hd, hdrep⟩ := surface_domain_fourier_exists_contDiff_one_rep hN
    ⟨surfaceLaplacian hN u, hAu⟩ n
  let q : ℝ → ℂ := fun y => ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y -
    (1 / y ^ 2 : ℝ) • d y
  have hq : ContinuousOn q (Ioi 0) := by
    have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))
    exact (continuousOn_const.mul hc.continuousOn).sub (hquot.smul hd.continuousOn)
  have hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
        ∫ y, φ y • q y := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    rw [surface_domain_fourier_weakODE hN u n hφ hb hcut]
    apply integral_congr_ae
    filter_upwards [hcrep, hdrep] with y hyc hyd
    by_cases hy : 0 < y
    · simp only [hyc hy, hyd hy, q]
    · have hzero : φ y = 0 := by
        by_contra hn
        exact hy (hb.trans_le (hcut y hn).1)
      simp only [hzero, zero_smul]
  obtain ⟨r, hr, hrrep, hrODE⟩ := exists_contDiff_two_rep_of_weak_secondDeriv
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n) hq hweak
  have hcr : c =ᵐ[volume.restrict (Ioi (0 : ℝ))] r := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hcrep, hrrep] with y hyc hyr hy
    exact (hyc hy).symm.trans (hyr hy)
  have heq := Measure.eqOn_open_of_ae_eq hcr isOpen_Ioi hc.continuousOn hr.continuousOn
  refine ⟨r, d, hr, hd, hrrep, hdrep, ?_⟩
  intro y hy
  rw [hrODE y hy]
  dsimp only [q]
  rw [heq hy]

/-- Every actual bounded spectral packet with two bounded spectral moments has a genuine `C²`
height coefficient and the exact first-moment radial source. -/
theorem surface_packet_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (f g h : BoundedBorelFunction ℝ)
    (hfg : ∀ r, g r = r * f r) (hgh : ∀ r, h r = r * g r)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN f u)) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN g u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  have hfgraph := surface_packet_graph hN f g hfg u
  have hggraph := surface_packet_graph hN g h hgh u
  have hfu := LinearPMap.mem_domain_of_mem_graph hfgraph
  have hgu := LinearPMap.mem_domain_of_mem_graph hggraph
  let v : (surfaceLaplacian hN).domain := ⟨_, hfu⟩
  have hAv : surfaceLaplacian hN v = surfaceBorelCalculus hN g u :=
    ((LinearPMap.image_iff hfu).mpr hfgraph).symm
  have hAvdom : surfaceLaplacian hN v ∈ (surfaceLaplacian hN).domain := by rwa [hAv]
  have hh := surface_secondDomain_fourier_exists_contDiff_two_rep hN v hAvdom n
  rwa [hAv] at hh

/-- The actual second spectral moment of a bounded nonnegative band. -/
def spectralBandSecondMoment (T : ℝ) : BoundedBorelFunction ℝ where
  toFun := (Icc 0 T).indicator (fun r => r ^ 2)
  measurable := (measurable_id.pow_const 2).indicator measurableSet_Icc
  bound := (Real.nnabs T) ^ 2
  norm_le r := by
    by_cases hr : r ∈ Icc 0 T
    · simp only [Set.indicator_of_mem hr, Real.norm_eq_abs,
        NNReal.coe_pow, Real.coe_nnabs]
      rw [abs_of_nonneg (sq_nonneg r)]
      exact (sq_le_sq₀ hr.1 (abs_nonneg T)).mpr (hr.2.trans (le_abs_self T))
    · simp only [Set.indicator_of_notMem hr, norm_zero]
      exact ((Real.nnabs T) ^ 2).property

lemma spectralBandSecondMoment_eq (T r : ℝ) :
    spectralBandSecondMoment T r = r * spectralBandMoment T r := by
  by_cases hr : r ∈ Icc 0 T <;>
    simp [spectralBandSecondMoment, spectralBandMoment, Set.indicator, hr, pow_two]

/-- The true surface PVM applied to any `L²` vector has a genuine `C²` Fourier representative
on every bounded band, with the actual first spectral moment in its radial equation. -/
theorem surface_band_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  rw [← surfaceBorelCalculus_band]
  exact surface_packet_fourier_exists_contDiff_two_rep hN _ _ _
    (spectralBandMoment_eq T) (spectralBandSecondMoment_eq T) u n

end Erdos287.KuznetsovRadial
