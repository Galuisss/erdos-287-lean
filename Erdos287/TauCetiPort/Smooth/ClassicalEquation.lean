import Erdos287.TauCetiPort.Smooth.Complementary
import Erdos287.TauCetiPort.Smooth.ClassicalUniqueness
import Erdos287.SpectralGap.CuspSmoothFourier

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare Filter
open scoped ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma heightFourierCoefficient_const_mul (F : UpperHalfPlane → ℂ) (a : ℂ) (n : ℤ) (y : ℝ) :
    heightFourierCoefficient (fun z => a * F z) n y = a * heightFourierCoefficient F n y := by
  unfold heightFourierCoefficient
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

/-- The original eigenvector's weak Fourier ODE holds classically for the actual smooth
reconstruction, at every positive height and every integer frequency. -/
theorem originalEigenfunction_fourier_ode {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient (originalEigenfunction hN u r heig) n) y =
      (((2 * Real.pi * (n : ℝ)) ^ 2 - (1 / 4 - r ^ 2) / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  have hspec := surfaceEigenvectorSmoothFourier_spec hN u (1 / 4 - r ^ 2) heig n
  have hae : heightFourierCoefficient (originalEigenfunction hN u r heig) n =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig n := by
    filter_upwards [ae_restrict_of_ae (originalEigenfunction_fourier_ae hN u hr hr' heig n),
      ae_restrict_of_ae hspec.2.1, ae_restrict_mem measurableSet_Ioi] with t ht hc htpos
    exact (ht htpos).symm.trans (hc htpos)
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (heightFourierCoefficient_contDiffOn (originalEigenfunction_coordinateSmooth hN u r heig) n).continuousOn
    hspec.1.continuousOn
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioi 2 hy, hspec.2.2.1 y hy, ← heq hy]

lemma originalEigenfunction_laplacian_fourier {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian (originalEigenfunction hN u r heig)) n y =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (originalEigenfunction hN u r heig) n y := by
  rw [SpectralGap.periodic_heightFourierCoefficient_laplacian
    (originalEigenfunction_coordinateSmooth hN u r heig)
    (originalEigenfunction_periodic hN u r heig) n hy,
    originalEigenfunction_fourier_ode hN u hr hr' heig n hy]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  ring

lemma hyperbolicLaplacian_horocycle_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => hyperbolicLaplacian F (horocyclePoint x y hy)) := by
  have hH := horizontalSecond_integrand_continuous hF 0 hy
  have he : (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase 0 x) =
      fun x : ℝ => horizontalSecond F (horocyclePoint x y hy) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    simp only [phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rfl
  have hs : Continuous (fun x : ℝ => horizontalSecond F (horocyclePoint x y hy) +
      verticalSecond F (horocyclePoint x y hy)) :=
    (he ▸ hH).add (hF.verticalSecond_continuous.comp (horocyclePoint_continuous hy))
  change Continuous (fun x : ℝ => (-(y ^ 2) : ℝ) •
    (horizontalSecond F (horocyclePoint x y hy) + verticalSecond F (horocyclePoint x y hy)))
  exact hs.const_smul (-(y ^ 2) : ℝ)

lemma smoothL2Domain_laplacian_periodic {N : ℕ} (F : smoothL2Domain N) :
    ∀ (k : ℤ) z, hyperbolicLaplacian F.val ((k : ℝ) +ᵥ z) = hyperbolicLaplacian F.val z := by
  intro k z
  let g := translation N k
  have he : (fun w => F.val (g.val • w)) = F.val := by
    funext w
    simpa only [gammaEffectiveProjection_smul] using F.property.1 (gammaEffectiveProjection N g) w
  have hh := hyperbolicLaplacian_mobius g.val z
    ((F.property.2.1 (g.val • z)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  rw [he] at hh
  simpa only [g, translation, UpperHalfPlane.modular_T_zpow_smul] using hh.symm

/-- The explicit smooth representative of the original eigengraph solves the classical
hyperbolic eigenfunction equation at every point of the upper half-plane. -/
theorem originalEigenfunction_laplacian {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (z : UpperHalfPlane) :
    hyperbolicLaplacian (originalEigenfunction hN u r heig) z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig z := by
  have hF := originalEigenfunction_coordinateSmooth hN u r heig
  have hpF := smoothL2Domain_laplacian_periodic
    (originalEigenvectorSmoothRepresentative hN u hr hr' heig)
  have hpG : ∀ (k : ℤ) w,
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig ((k : ℝ) +ᵥ w) =
        ((1 / 4 - r ^ 2 : ℝ) : ℂ) * originalEigenfunction hN u r heig w := by
    intro k w
    rw [originalEigenfunction_periodic]
  have he : ∀ n : ℤ,
      heightFourierCoefficient (hyperbolicLaplacian (originalEigenfunction hN u r heig)) n z.im =
      heightFourierCoefficient (fun w => ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
        originalEigenfunction hN u r heig w) n z.im := by
    intro n
    rw [heightFourierCoefficient_const_mul]
    exact originalEigenfunction_laplacian_fourier hN u hr hr' heig n z.im_pos
  have h := horocycle_eq_of_fourier_eq z.im_pos
    (hyperbolicLaplacian_horocycle_continuous hF z.im_pos)
    (show Continuous (fun x : ℝ => ((1 / 4 - r ^ 2 : ℝ) : ℂ) *
      originalEigenfunction hN u r heig (horocyclePoint x z.im z.im_pos)) from
      continuous_const.mul (hF.continuous.comp (horocyclePoint_continuous z.im_pos)))
    hpF hpG he z.re
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  rwa [hz] at h

/-- The automatic representative solves the original classical Laplacian equation pointwise. -/
theorem smallEigenvectorSmoothRepresentative_laplacian {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) (z : UpperHalfPlane) :
    hyperbolicLaplacian (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig).val z =
      (lam : ℂ) * (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig).val z := by
  have he : surfaceLaplacian hN u = ((1 / 4 - complementaryOrder lam ^ 2 : ℝ) : ℂ) • u.val := by
    rwa [complementaryOrder_eigenvalue hlam]
  change hyperbolicLaplacian (originalEigenfunction hN u (complementaryOrder lam) he) z =
    (lam : ℂ) * originalEigenfunction hN u (complementaryOrder lam) he z
  have h := originalEigenfunction_laplacian hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) he z
  rwa [complementaryOrder_eigenvalue hlam] at h

/-- The original Friedrichs eigengraph lies in the genuine smooth differential Laplacian graph
throughout the nonnegative complementary range. -/
theorem surface_eigengraph_mem_actualGraph {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    (u, (lam : ℂ) • u) ∈ actualLaplacianGraph N := by
  have hd := LinearPMap.mem_domain_of_mem_graph heig
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr heig).symm
  let F := smallEigenvectorSmoothRepresentative hN ⟨u, hd⟩ lam hlam0 hlam he
  have hF : smoothL2Embedding N F = u :=
    smallEigenvectorSmoothRepresentative_embedding hN ⟨u, hd⟩ lam hlam0 hlam he
  refine ⟨F, (lam : ℂ) • F, ?_, ?_⟩
  · simp only [map_smul, hF]
  · funext z
    exact (smallEigenvectorSmoothRepresentative_laplacian hN ⟨u, hd⟩ lam hlam0 hlam he z).symm

end

end Erdos287.TauCetiPort.Smooth
