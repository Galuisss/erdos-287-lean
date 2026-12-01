module

public import Erdos287.SpectralGap.FullBand.Basis
public import Erdos287.SpectralGap.SpectralAtoms
public import Erdos287.SpectralGap.CuspEigenMultiplicity

@[expose] public section

namespace Erdos287.SpectralGap.FullBand

open MeasureTheory Set MaassPoincare SpectralResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

/-- A genuine resolvent eigenvector has its scalar spectral measure at its eigenvalue. -/
lemma resolvent_eigen_ae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) (c : ℝ)
    (hu : R u = (c : ℂ) • u) :
    ∀ᵐ t : spectrum ℝ R ∂scalarMeasure R hR u, (t : ℝ) = c := by
  let idf : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  let cf : C(spectrum ℝ R, ℝ) := c • (1 : C(spectrum ℝ R, ℝ))
  have he : ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ idf =
      ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ cf := by
    apply (cyclicIsometry R hR u).injective
    rw [cyclicIsometry_continuous, cyclicIsometry_continuous]
    change cfcHom hR idf u = cfcHom hR (c • (1 : C(spectrum ℝ R, ℝ))) u
    rw [show cfcHom hR idf = R from cfcHom_id hR, map_smul, map_one]
    change R u = (c : ℂ) • u
    exact hu
  have heae := (Lp.ext_iff.mp he)
  filter_upwards [heae,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) idf,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) cf] with t ht hi hc
  rw [hi, hc] at ht
  simpa only [idf, cf, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using ht

lemma spectralProjection_eq_self_of_ae_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hae : ∀ᵐ t ∂scalarMeasure R hR u, t ∈ s) :
    spectralProjection R hR s hs u = u := by
  have hind : indicatorConstLp (μ := scalarMeasure R hR u)
      2 hs (measure_ne_top _ _) (1 : ℝ) =
      ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ)) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
        (scalarMeasure R hR u) (1 : C(spectrum ℝ R, ℝ)), hae] with t hi hc ht
    rw [hi, hc]
    exact indicator_of_mem ht _
  change cyclicIsometry R hR u _ = u
  rw [hind, cyclicIsometry_continuous, map_one]
  rfl

lemma spectralProjection_eq_zero_of_ae_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hae : ∀ᵐ t ∂scalarMeasure R hR u, t ∉ s) :
    spectralProjection R hR s hs u = 0 := by
  have hind : indicatorConstLp (μ := scalarMeasure R hR u)
      2 hs (measure_ne_top _ _) (1 : ℝ) = 0 := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      Lp.coeFn_zero ℝ 2 (scalarMeasure R hR u), hae] with t hi hz ht
    rw [hi, hz]
    exact indicator_of_notMem ht _
  change cyclicIsometry R hR u _ = 0
  rw [hind, map_zero]

/-- Exact original surface-PVM action on an actual nonnegative Laplacian eigenvector. -/
theorem projection_eigengraph {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Lp ℂ 2 (quotientArea N))
    (hg : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph)
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB u = if lam ∈ B then u else 0 := by
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  have hne : (lam : ℂ) + 1 ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  have heR := surfaceEigenvector_resolvent hN hne ⟨u, hd⟩ he
  have heRc : surfaceResolvent hN u = (((lam + 1)⁻¹ : ℝ) : ℂ) • u := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one] using heR
  have hae : ∀ᵐ t : spectrum ℝ (surfaceResolvent hN)
      ∂scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u,
      operatorParameter (t : ℝ) = lam := by
    filter_upwards [resolvent_eigen_ae (surfaceResolvent hN)
      (surfaceResolvent_isSelfAdjoint hN) u (lam + 1)⁻¹ heRc] with t ht
    simp only [operatorParameter, ht, inv_inv, add_sub_cancel_right]
  change spectralProjection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    {t | operatorParameter (t : ℝ) ∈ B} _ u = _
  split_ifs with hm
  · apply spectralProjection_eq_self_of_ae_mem
    filter_upwards [hae] with t ht
    rwa [ht]
  · apply spectralProjection_eq_zero_of_ae_notMem
    filter_upwards [hae] with t ht
    rwa [ht]

end

end Erdos287.SpectralGap.FullBand
