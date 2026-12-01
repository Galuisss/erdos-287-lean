import Erdos287.TauCetiPort.Smooth.Representative
import Erdos287.TauCetiPort.Smooth.Fourier

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma heightFourierCoefficient_add_height {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (φ : ℝ → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => F z + φ z.im) n y =
      heightFourierCoefficient F n y + if n = 0 then φ y else 0 := by
  rw [heightFourierCoefficient_eq _ n hy, heightFourierCoefficient_eq F n hy]
  unfold fourierCoefficient
  simp only [horocyclePoint_im, add_mul]
  have h1 : IntervalIntegrable (fun x : ℝ => F (horocyclePoint x y hy) * phase (-n) x) volume 0 1 :=
    ((hF.comp (horocyclePoint_continuous hy)).mul (phase_continuous (-n))).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => φ y * phase (-n) x) volume 0 1 :=
    (continuous_const.mul (phase_continuous (-n))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_phase]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- The full original eigenfunction, with its actual smooth zero Fourier mode retained. -/
def originalEigenfunction {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (z : UpperHalfPlane) : ℂ :=
  exceptionalFourierReconstruction hN u.val r z +
    surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig 0 z.im

lemma originalEigenfunction_coordinateSmooth {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    CoordinateSmooth (originalEigenfunction hN u r heig) := by
  intro z
  have h0 := (surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig 0).1
  have hheight := (h0.contDiffAt (isOpen_Ioi.mem_nhds z.im_pos)).comp (z : ℂ)
    Complex.imCLM.contDiff.contDiffAt
  apply ((exceptionalFourierReconstruction_coordinateSmooth hN u.val r z).add hheight).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
  simp only [originalEigenfunction, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rfl

lemma originalEigenfunction_periodic {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    ∀ (k : ℤ) z, originalEigenfunction hN u r heig ((k : ℝ) +ᵥ z) =
      originalEigenfunction hN u r heig z := by
  intro k z
  simp only [originalEigenfunction, exceptionalFourierReconstruction_periodic, UpperHalfPlane.vadd_im]

lemma originalEigenfunction_fourier_ae {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) (n : ℤ) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y =
      heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  unfold originalEigenfunction
  by_cases hn : n = 0
  · subst n
    filter_upwards [(surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig 0).2.1]
      with y hy hypos
    rw [heightFourierCoefficient_add_height
      (exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ _ hypos,
      exceptionalFourierReconstruction_fourier hN u.val r hypos]
    simpa only [exceptionalReconstructionCoefficient, exceptionalCoefficient_zero,
      mul_zero, zero_mul, ↓reduceIte, zero_add] using hy hypos
  · have he := SpectralGap.surfaceEigenvector_fourier_fullCoefficient hN u hr hr' heig hn
    have hae := (ae_restrict_iff' measurableSet_Ioi).mp he
    filter_upwards [hae] with y hy hypos
    rw [heightFourierCoefficient_add_height
      (exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ _ hypos,
      exceptionalFourierReconstruction_fourier hN u.val r hypos, ite_eq_right hn, add_zero, hy hypos]
    simp only [exceptionalReconstructionCoefficient, mul_assoc]

/-- The actual original surface eigengraph has a genuine smooth automorphic representative,
including the noncuspidal zero mode. -/
theorem originalEigenfunction_ae_invariant {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    (originalEigenfunction hN u r heig =ᵐ[volume] surfaceL2Lift u.val) ∧
      ∀ (g : effectiveGamma0 N) z, originalEigenfunction hN u r heig (g • z) =
        originalEigenfunction hN u r heig z :=
  SmoothBridge.ae_eq_and_invariant_of_fourier hN u.val
    (originalEigenfunction_coordinateSmooth hN u r heig).continuous
    (originalEigenfunction_periodic hN u r heig)
    (originalEigenfunction_fourier_ae hN u hr hr' heig)

/-- Automatic genuine smooth `L²` representative of every original complementary eigenvector. -/
def originalEigenvectorSmoothRepresentative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) : smoothL2Domain N :=
  ⟨originalEigenfunction hN u r heig,
    (originalEigenfunction_ae_invariant hN u hr hr' heig).2,
    originalEigenfunction_coordinateSmooth hN u r heig,
    (surfaceL2Lift_memLp_fundamentalDomain u.val).ae_eq
      (ae_restrict_of_ae (originalEigenfunction_ae_invariant hN u hr hr' heig).1.symm)⟩

/-- The automatic smooth representative is the exact original quotient `L²` eigenvector. -/
theorem originalEigenvectorSmoothRepresentative_embedding {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    smoothL2Embedding N (originalEigenvectorSmoothRepresentative hN u hr hr' heig) = u.val := by
  apply smoothL2Embedding_eq_of_ae_surfaceL2Lift
  exact (originalEigenfunction_ae_invariant hN u hr hr' heig).1

end

end Erdos287.TauCetiPort.Smooth
