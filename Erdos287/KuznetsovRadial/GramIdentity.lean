import Erdos287.KuznetsovRadial.KAverage
import Erdos287.KuznetsovRadial.BandResolution
import Erdos287.MaassPoincare.GramBridge

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

/-- The actual finite-band spectral Poincaré vector, expressed by its native physical K
transform and concrete actual Fourier coefficient vector. -/
def bandPoincareSpectralVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (φ : ℝ → ℂ) : Lp ℂ 2 (quotientArea N) :=
  complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (averagedKProfile (operatorCoordinate (bandLaplacian hN T)) (bandFourierFrequency n) φ)
    (bandRadialCoefficient hN T n hn)

lemma bandPoincareSpectralVector_eq_projection {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    bandPoincareSpectralVector hN T n hn φ =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (poincareL2 hN n hφ hb hcut) :=
  (band_project_poincare_eq_K_calculus hN T n hn hφ hb hcut).symm

/-- Genuine finite-band K spectral Poincaré vectors converge strongly to the actual quotient
Poincaré vector. The convergence includes the full continuous spectrum. -/
theorem bandPoincareSpectralVector_tendsto {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Tendsto (fun j : ℕ => bandPoincareSpectralVector hN (j : ℝ) n hn φ)
      atTop (𝓝 (poincareL2 hN n hφ hb hcut)) := by
  have he (j : ℕ) := bandPoincareSpectralVector_eq_projection hN (j : ℝ) n hn hφ hb hcut
  simpa only [he] using surface_band_tendsto hN (poincareL2 hN n hφ hb hcut)

/-- The complete actual Gram pairing is the limit of the genuine native K spectral Gram
pairings, with no unproved eigenfunction expansion or Eisenstein data. -/
theorem nativeK_gram_tendsto {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandPoincareSpectralVector hN (j : ℝ) m hm ψ)
      (bandPoincareSpectralVector hN (j : ℝ) n hn φ)) atTop
      (𝓝 (inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut))) :=
  (bandPoincareSpectralVector_tendsto hN m hm hψ hc hψcut).inner
    (bandPoincareSpectralVector_tendsto hN n hn hφ hb hφcut)

/-- The actual full K spectral side equals the genuine quotient diagonal plus actual project
Kloosterman sums times the explicit two-variable geometric Gram transforms. -/
theorem nativeK_gram_geometric_kloosterman {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandPoincareSpectralVector hN (j : ℝ) m hm ψ)
      (bandPoincareSpectralVector hN (j : ℝ) n hn φ)) atTop
      (𝓝 ((if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * modulusGram n m φ ψ q.val)) := by
  have hh := nativeK_gram_tendsto hN n m hn hm hφ hψ hb hc hφcut hψcut
  rwa [poincareL2_inner_geometric_kloosterman hN n m hφ hψ hb hc hφcut hψcut] at hh

end Erdos287.KuznetsovRadial
