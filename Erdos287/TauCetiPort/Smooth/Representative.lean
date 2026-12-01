import Erdos287.TauCetiPort.Smooth.Reconstruction
import Erdos287.TauCetiPort.SmoothBridge.SeriesFourier
import Erdos287.TauCetiPort.SmoothBridge.Reconstruction

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

def exceptionalReconstructionCoefficient {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * exceptionalCoefficient hN u r n *
    (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)

lemma exceptionalFourierReconstruction_periodic {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) :
    ∀ (k : ℤ) z, exceptionalFourierReconstruction hN u r ((k : ℝ) +ᵥ z) =
      exceptionalFourierReconstruction hN u r z :=
  SmoothBridge.periodic_of_eq_phase_series (exceptionalReconstructionCoefficient hN u r)
    (exceptionalFourierReconstruction_eq_tsum hN u r)

lemma exceptionalFourierReconstruction_fourier {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    heightFourierCoefficient (exceptionalFourierReconstruction hN u r) n y =
      exceptionalReconstructionCoefficient hN u r n y :=
  SmoothBridge.heightFourierCoefficient_eq_of_phase_series
    (exceptionalReconstructionCoefficient hN u r)
    (exceptionalFourierReconstruction_eq_tsum hN u r) hy
    (exceptionalFourierReconstruction_summable hN u r hy) n

/-- The original measurable eigenvector and the concrete smooth reconstruction have exactly the
same genuine horocycle Fourier coefficients, including the actual cuspidal zero mode. -/
theorem surfaceEigenvector_reconstruction_fourier_ae {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hcusp : u.val ∈ cuspInfinitySpace hN) (n : ℤ) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y =
      heightFourierCoefficient (exceptionalFourierReconstruction hN u.val r) n y := by
  by_cases hn : n = 0
  · subst n
    filter_upwards [zeroMode_of_mem_cuspInfinitySpace hN u.val hcusp] with y hy hypos
    rw [hy hypos, exceptionalFourierReconstruction_fourier hN u.val r hypos]
    simp only [exceptionalReconstructionCoefficient, exceptionalCoefficient_zero, mul_zero, zero_mul]
  · have he := SpectralGap.surfaceEigenvector_fourier_fullCoefficient hN u hr hr' heig hn
    have hae := (ae_restrict_iff' measurableSet_Ioi).mp he
    filter_upwards [hae] with y hy hypos
    rw [hy hypos, exceptionalFourierReconstruction_fourier hN u.val r hypos]
    simp only [exceptionalReconstructionCoefficient, mul_assoc]

/-- Every genuine complementary cuspidal surface eigenvector has the explicit Fourier--K smooth
representative in its original full upper-half-plane a.e. class, with pointwise automorphy. -/
theorem surfaceEigenvector_reconstruction_ae_invariant {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hcusp : u.val ∈ cuspInfinitySpace hN) :
    (exceptionalFourierReconstruction hN u.val r =ᵐ[volume] surfaceL2Lift u.val) ∧
      ∀ (g : effectiveGamma0 N) z,
        exceptionalFourierReconstruction hN u.val r (g • z) =
          exceptionalFourierReconstruction hN u.val r z := by
  exact SmoothBridge.ae_eq_and_invariant_of_fourier hN u.val
    (exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous
    (exceptionalFourierReconstruction_periodic hN u.val r)
    (surfaceEigenvector_reconstruction_fourier_ae hN u hr hr' heig hcusp)

lemma smoothL2Embedding_eq_of_ae_surfaceL2Lift {N : ℕ}
    (u : Lp ℂ 2 (quotientArea N)) (F : smoothL2Domain N)
    (hF : F.val =ᵐ[volume] surfaceL2Lift u) : smoothL2Embedding N F = u := by
  have hFm : Measurable (smoothSurfaceFunction F) :=
    measurable_from_quotient.mpr F.property.2.1.continuous.measurable
  have hq : smoothSurfaceFunction F =ᵐ[quotientArea N] surfaceL2MeasurableRep u := by
    apply (ae_map_iff (show Measurable (surfaceProjection N) from measurable_quotient_mk'').aemeasurable
      (measurableSet_eq_fun hFm (surfaceL2MeasurableRep_measurable u))).mpr
    exact ae_restrict_of_ae hF
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp F).coeFn_toLp, hq,
    surfaceL2MeasurableRep_ae u] with q hF hq hu
  change smoothL2Embedding N F q = smoothSurfaceFunction F q at hF
  exact hF.trans (hq.trans hu.symm)

/-- The selected actual smooth automorphic `L²` representative of the original surface eigenvector.
The function is its explicit Fourier--K reconstruction. -/
def surfaceEigenvectorSmoothRepresentative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hcusp : u.val ∈ cuspInfinitySpace hN) : smoothL2Domain N :=
  ⟨exceptionalFourierReconstruction hN u.val r,
    (surfaceEigenvector_reconstruction_ae_invariant hN u hr hr' heig hcusp).2,
    exceptionalFourierReconstruction_coordinateSmooth hN u.val r,
    (surfaceL2Lift_memLp_fundamentalDomain u.val).ae_eq
      (ae_restrict_of_ae (surfaceEigenvector_reconstruction_ae_invariant hN u hr hr' heig hcusp).1.symm)⟩

/-- The concrete smooth representative embeds to the exact original quotient eigenvector. -/
theorem surfaceEigenvectorSmoothRepresentative_embedding {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hcusp : u.val ∈ cuspInfinitySpace hN) :
    smoothL2Embedding N (surfaceEigenvectorSmoothRepresentative hN u hr hr' heig hcusp) = u.val := by
  apply smoothL2Embedding_eq_of_ae_surfaceL2Lift
  exact (surfaceEigenvector_reconstruction_ae_invariant hN u hr hr' heig hcusp).1

end

end Erdos287.TauCetiPort.Smooth
