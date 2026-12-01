import Erdos287.DoubleHeight.NativeProfiles
import Erdos287.PoincareBound.ScaledSynthesis
import Erdos287.SpectralProbe.ProjectionBounds

/-! Bounds uniform in Fourier tensor frequency and actual spectral-band cutoff. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound KuznetsovRadial SpectralProbe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma combinationL2_singleton {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    combinationL2 hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut) =
      poincareL2 hN n hφ hb hcut := by
  apply Lp.ext
  have hc := (memLp_surfaceCombination hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)).coeFn_toLp
  have hp := (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp
  filter_upwards [hc, hp] with q hc hp
  change (combinationL2 hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)) q =
    surfaceCombination N {n} (fun _ => 1) (fun _ => φ) q at hc
  change (poincareL2 hN n hφ hb hcut) q = seriesOnSurface N n φ q at hp
  rw [hc, hp]
  simp only [surfaceCombination, Finset.sum_singleton, one_mul]

lemma poincareL2_norm_sq_bound {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖poincareL2 hN n hφ hb hcut‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * ‖φ y‖ ^ 2 := by
  have hs := combinationL2_synthesis_bound hN {n} (fun _ => 1) (fun _ => φ) (fun _ _ => hφ) hb (fun _ _ => hcut)
  rw [combinationL2_singleton hN n hφ hb hcut] at hs
  simpa only [Finset.sum_singleton, norm_one, one_pow, one_mul] using hs

lemma nativeProbeSpectralVector_norm_sq_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) :
    ‖nativeProbeSpectralVector hN T n hn g‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * (l / (n.natAbs : ℝ)))) * logMass g := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  let hφ := sqrtProfile_continuous hg (n.natAbs : ℝ)
  let hφcut : ∀ y : ℝ, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → l / (n.natAbs : ℝ) ≤ y ∧ y ≤ U / (n.natAbs : ℝ) :=
    fun y hy => sqrtProfile_heightSupport hn0 hcut hy
  have he : nativeProbeSpectralVector hN T n hn g =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (poincareL2 hN n hφ (div_pos hl hn0) hφcut) :=
    (band_project_scaledPoincare_eq_native_calculus hN T n hn hg hl hcut (div_pos hl hn0) hφcut).symm
  rw [he]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN (Icc 0 T) measurableSet_Icc
    (poincareL2 hN n hφ (div_pos hl hn0) hφcut)) 2
  apply hp.trans
  have hbound := poincareL2_norm_sq_bound hN n hφ (div_pos hl hn0) hφcut
  rw [sqrtProfile_mass g hn0] at hbound
  exact hbound

lemma nativeTensorProbe_logMass (χ : ℝ → ℝ) (t : ℝ) :
    logMass (nativeTensorProbe χ t) = logMass (nativeTensorProbe χ 0) := by
  unfold logMass nativeTensorProbe
  simp only [positiveProbe_norm]

/-- One bound covers every tensor frequency and every actual finite spectral band. -/
theorem nativeTensorSpectralVector_uniform_bound {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (T t : ℝ) :
    ‖nativeProbeSpectralVector hN T n hn (nativeTensorProbe χ t)‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * ((Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)))) *
        logMass (nativeTensorProbe χ 0) := by
  have hh := nativeProbeSpectralVector_norm_sq_bound hN T n hn (nativeTensorProbe_continuous hc hχ t)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (fun s hs => nativeTensorProbe_support hχ t hs)
  rwa [nativeTensorProbe_logMass] at hh

end
end Erdos287.DoubleHeight
