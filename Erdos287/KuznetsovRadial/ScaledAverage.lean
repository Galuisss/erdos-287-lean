import Erdos287.KuznetsovRadial.KAverage
import Erdos287.SpectralProbe.HighFrequency
import Erdos287.SpectralProbe.ContinuousLow

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution SpectralProbe MaassPoincare PoincareBound

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The genuine common spectral average of a logarithmic probe, with native K at physical
argument `2πs`; its definition includes the continuous real/imaginary spectral transition. -/
def nativeProbeProfile (p : C(KSpace, ℝ)) (g : ℝ → ℂ) : C(KSpace, ℂ) :=
  averagedKProfile p (2 * Real.pi) (sqrtProfile g 1)

lemma averagedKProfile_sqrtProfile_apply (p : C(KSpace, ℝ)) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (r : KSpace) :
    averagedKProfile p (2 * Real.pi * c) (sqrtProfile g c) r =
      complexProbeAverage g (fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re) := by
  let k : ℝ → ℝ := fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re
  rw [averagedKProfile_apply p (by positivity) (sqrtProfile_continuous hg c) (div_pos hl hc)
    (fun _ hy => sqrtProfile_heightSupport hc hcut hy) r]
  calc
    _ = ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile g c y *
        conj ((Real.sqrt y : ℂ) * 1 * (k (c * y) : ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [show (2 * Real.pi * c) * y = 2 * Real.pi * (c * y) by ring]
      simp only [k, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, mul_one]
    _ = complexProbeAverage g k := by
      simpa only [map_one, one_mul] using complex_logProbe_pairing_of_ae
        (fun y => (Real.sqrt y : ℂ) * 1 * (k (c * y) : ℂ)) g k 1 hc EventuallyEq.rfl

lemma nativeProbeProfile_apply (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (r : KSpace) :
    nativeProbeProfile p g r =
      complexProbeAverage g (fun s => (BesselTransform.K (spectralOrder (p r)) (2 * Real.pi * s)).re) := by
  simpa only [nativeProbeProfile, mul_one] using
    averagedKProfile_sqrtProfile_apply p (by norm_num : (0 : ℝ) < 1) hg hl hcut r

/-- The physical Fourier-frequency scaling cancels exactly in the true spectral K average. -/
theorem averagedKProfile_sqrtProfile (p : C(KSpace, ℝ)) {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) :
    averagedKProfile p (2 * Real.pi * c) (sqrtProfile g c) = nativeProbeProfile p g := by
  ext r
  rw [averagedKProfile_sqrtProfile_apply p hc hg hl hcut,
    nativeProbeProfile_apply p hg hl hcut]

lemma nativeProbeProfile_regular_apply (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nativeProbeProfile p g r = complexProbeAverage g
      (fun s => BesselTransform.kCosine (Real.sqrt (p r - 1 / 4)) (2 * Real.pi * s)) := by
  rw [nativeProbeProfile_apply p hg hl hcut]
  simp only [spectralOrder_of_ge hr, BesselTransform.K_imag_eq_kCosine, Complex.ofReal_re]

/-- The actual projected scaled Poincaré probe is a single common native spectral multiplier
of its concrete Fourier coefficient vector, uniformly in every nonzero Fourier frequency. -/
theorem band_project_scaledPoincare_eq_native_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
        (bandRadialCoefficient hN T n hn) := by
  rw [band_project_poincare_eq_K_calculus hN T n hn (sqrtProfile_continuous hg _) hb hcut]
  have hprofile := averagedKProfile_sqrtProfile (operatorCoordinate (bandLaplacian hN T))
    (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn) hg hl hgcut
  exact congrArg (fun f : C(spectrum ℝ (bandLaplacian hN T), ℂ) =>
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) f
      (bandRadialCoefficient hN T n hn)) hprofile

lemma complexProbeAverage_scaledProbe (t u : ℝ) :
    complexProbeAverage (scaledProbe u) (fun s => BesselTransform.kCosine t (2 * Real.pi * s)) =
      (regularAverage t u : ℂ) := by
  unfold complexProbeAverage regularAverage scaledProbe probe
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  ring

lemma nativeProbeProfile_low_regular (p : C(KSpace, ℝ)) {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nativeProbeProfile p (scaledProbe 10000) r = (regularAverage (Real.sqrt (p r - 1 / 4)) 10000 : ℂ) := by
  rw [nativeProbeProfile_regular_apply p (scaledProbe_continuous 10000)
    (by norm_num : (0 : ℝ) < 10000)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hr,
    complexProbeAverage_scaledProbe]

lemma nativeProbeProfile_high_regular (p : C(KSpace, ℝ)) (τ : ℝ)
    {r : KSpace} (hr : 1 / 4 ≤ p r) :
    nativeProbeProfile p (chirpedProbe τ (1 / 1000)) r =
      highPhysicalAverage (Real.sqrt (p r - 1 / 4)) τ := by
  rw [nativeProbeProfile_regular_apply p (chirpedProbe_continuous τ (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun s hs => chirpedProbe_support τ (by norm_num : (0 : ℝ) < 1 / 1000) hs) hr,
    complexProbeAverage_eq_highPhysicalAverage]

end Erdos287.KuznetsovRadial
