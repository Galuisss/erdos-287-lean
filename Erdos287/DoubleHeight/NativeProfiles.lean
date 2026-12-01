import Erdos287.DoubleHeight.PositiveProbes
import Erdos287.DoubleHeight.BilinearAverages
import Erdos287.KuznetsovRadial.DIGramSpectral

/-! The double-height Fourier tensor expansion in the actual native K spectral profiles. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial SpectralProbe
open scoped Topology FourierTransform

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def logKProfile (p : C(KSpace, ℝ)) (u : ℝ) : C(KSpace, ℂ) :=
  complexifyProfile (kProfile p (Real.exp u))

lemma logKProfile_continuous (p : C(KSpace, ℝ)) : Continuous (logKProfile p) := by
  have hc : Continuous (fun u : ℝ => kProfile p (Real.exp u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (hasDerivAt_kProfile p (Real.exp_pos u)).continuousAt.comp (f := Real.exp) (x := u) Real.continuous_exp.continuousAt
  exact complexifyProfile.continuous.comp hc

lemma logKProfile_star (p : C(KSpace, ℝ)) (u : ℝ) : star (logKProfile p u) = logKProfile p u := by
  ext r
  simp only [logKProfile, ContinuousMap.star_apply, complexifyProfile_apply, Complex.star_def, Complex.conj_ofReal]

def nativeTensorProbe (χ : ℝ → ℝ) (t s : ℝ) : ℂ := positiveProbe χ t (2 * Real.pi * s)

lemma nativeTensorProbe_continuous {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) : Continuous (nativeTensorProbe χ t) :=
  (positiveProbe_continuous hc hχ t).comp (continuous_const.mul continuous_id)

lemma nativeTensorProbe_support {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {s : ℝ} (hs : nativeTensorProbe χ t s ≠ 0) :
    Real.exp A / (2 * Real.pi) ≤ s ∧ s ≤ Real.exp B / (2 * Real.pi) := by
  have hh := positiveProbe_support hχ t hs
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    simpa only [mul_comm] using hh.1
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    simpa only [mul_comm] using hh.2

lemma logKernelAverage_nativeProfile (p : C(KSpace, ℝ)) {χ : ℝ → ℝ} (hc : Continuous χ)
    (hcχ : HasCompactSupport χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) :
    logKernelAverage χ (logKProfile p) t = nativeProbeProfile p (nativeTensorProbe χ t) := by
  have hi := integrable_logProbe_kernel hc hcχ (logKProfile_continuous p) t
  ext r
  rw [logKernelAverage, ContinuousMap.integral_apply hi,
    nativeProbeProfile_apply p (nativeTensorProbe_continuous hc hχ t)
      (by positivity : 0 < Real.exp A / (2 * Real.pi)) (fun s hs => nativeTensorProbe_support hχ t hs) r]
  change (∫ u : ℝ, logProbe χ t u * (kProfile p (Real.exp u) r : ℂ)) = _
  simp_rw [kProfile_apply p (Real.exp_pos _)]
  calc
    _ = ∫ a in Ioi (0 : ℝ), (1 / a : ℝ) •
        (positiveProbe χ t a * ((BesselTransform.K (spectralOrder (p r)) a).re : ℂ)) := by
      symm
      calc
        _ = ∫ a in Ioi (0 : ℝ), a⁻¹ •
            (logProbe χ t (Real.log a) * ((BesselTransform.K (spectralOrder (p r)) (Real.exp (Real.log a))).re : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro a ha
          dsimp only
          rw [positiveProbe, ite_eq_left (show 0 < a from ha), Real.exp_log (show 0 < a from ha), one_div]
        _ = _ := by
          convert! integral_comp_log_Ioi_zero (fun u : ℝ => logProbe χ t u *
            ((BesselTransform.K (spectralOrder (p r)) (Real.exp u)).re : ℂ)) using 1
    _ = _ := by
      exact (complex_logIntegral_dilate
        (fun a => positiveProbe χ t a * ((BesselTransform.K (spectralOrder (p r)) a).re : ℂ))
        (by positivity : (0 : ℝ) < 2 * Real.pi)).symm

lemma star_logKernelAverage (p : C(KSpace, ℝ)) (χ : ℝ → ℝ) (t : ℝ) :
    star (logKernelAverage χ (logKProfile p) t) = logKernelAverage χ (logKProfile p) (-t) := by
  have he := (starL' ℝ : C(KSpace, ℂ) ≃L[ℝ] C(KSpace, ℂ)).integral_comp_comm (μ := (volume : Measure ℝ))
    (fun u : ℝ => logProbe χ t u • logKProfile p u)
  change (∫ u : ℝ, star (logProbe χ t u • logKProfile p u)) = star (logKernelAverage χ (logKProfile p) t) at he
  rw [← he]
  unfold logKernelAverage
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by dsimp only; rw [star_smul, star_logProbe, logKProfile_star])

def doubleLogKProfile (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ) : C(KSpace, ℂ) :=
  ∫ q : ℝ × ℝ, B !₂[q.1, q.2] • (logKProfile p q.1 * logKProfile p q.2)

theorem doubleLogKProfile_fourier (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) :
    doubleLogKProfile p B = ∫ ξ : Plane, (𝓕 B) ξ •
      diKTransformProfile p (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) := by
  have he := fourier_bilinear_tensor B hχ hψ hcχ hcψ hχone hψone
    (logKProfile_continuous p) (logKProfile_continuous p) (ContinuousLinearMap.mul ℂ C(KSpace, ℂ))
  change doubleLogKProfile p B = ∫ ξ : Plane, (𝓕 B) ξ •
    (logKernelAverage χ (logKProfile p) (ξ 0) * logKernelAverage ψ (logKProfile p) (ξ 1)) at he
  rw [he]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  dsimp only
  congr 1
  have hstar := star_logKernelAverage p ψ (-ξ 1)
  rw [neg_neg] at hstar
  rw [← hstar, logKernelAverage_nativeProfile p hχ hcχ hsχ, logKernelAverage_nativeProfile p hψ hcψ hsψ]
  rfl

lemma integrable_doubleLogKProfile_fourier (p : C(KSpace, ℝ)) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ •
      diKTransformProfile p (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))) := by
  have hi := integrable_fourier_kernel_averages B hχ hψ hcχ hcψ (logKProfile_continuous p)
    (logKProfile_continuous p) (ContinuousLinearMap.mul ℂ C(KSpace, ℂ))
  have he : (fun ξ : Plane => (𝓕 B) ξ •
      (logKernelAverage χ (logKProfile p) (ξ 0) * logKernelAverage ψ (logKProfile p) (ξ 1))) =
      (fun ξ : Plane => (𝓕 B) ξ • diKTransformProfile p (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))) := by
    funext ξ
    dsimp only
    congr 1
    have hstar := star_logKernelAverage p ψ (-ξ 1)
    rw [neg_neg] at hstar
    rw [← hstar, logKernelAverage_nativeProfile p hχ hcχ hsχ, logKernelAverage_nativeProfile p hψ hcψ hsψ]
    rfl
  rw [← he]
  exact hi

end
end Erdos287.DoubleHeight
