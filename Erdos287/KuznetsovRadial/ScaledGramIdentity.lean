import Erdos287.KuznetsovRadial.GramIdentity
import Erdos287.KuznetsovRadial.GeometricProfile
import Erdos287.KuznetsovRadial.ScaledAverage

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare PoincareBound

/-- The actual common native spectral probe applied to the concrete actual finite-band
Fourier coefficient vector. -/
def nativeProbeSpectralVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (g : ℝ → ℂ) : Lp ℂ 2 (quotientArea N) :=
  complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) g) (bandRadialCoefficient hN T n hn)

lemma nativeProbeSpectralVector_tendsto {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {g : ℝ → ℂ} (hg : Continuous g) {l U : ℝ} (hl : 0 < l)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Tendsto (fun j : ℕ => nativeProbeSpectralVector hN (j : ℝ) n hn g) atTop
      (𝓝 (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut)) := by
  have he (j : ℕ) := band_project_scaledPoincare_eq_native_calculus hN (j : ℝ) n hn hg hl hgcut hb hcut
  simpa only [he, nativeProbeSpectralVector] using
    surface_band_tendsto hN (poincareL2 hN n (sqrtProfile_continuous hg _) hb hcut)

/-- The actual complete K spectral Gram identity in standard DI physical modulus coordinates.
Its geometric test is the explicit rational-phase convolution of the two original probes. -/
theorem nativeK_scaled_gram_diGeometric {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (nativeProbeSpectralVector hN (j : ℝ) m hm h)
      (nativeProbeSpectralVector hN (j : ℝ) n hn g)) atTop
      (𝓝 ((if n = m then (∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r))) else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
            ((1 / (q.val : ℝ) : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
              (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val)))) := by
  have hs : Tendsto (fun j : ℕ => inner ℂ
      (nativeProbeSpectralVector hN (j : ℝ) m hm h)
      (nativeProbeSpectralVector hN (j : ℝ) n hn g)) atTop
      (𝓝 (inner ℂ (poincareL2 hN m (sqrtProfile_continuous hh _) hc hψcut)
        (poincareL2 hN n (sqrtProfile_continuous hg _) hb hφcut))) :=
    (nativeProbeSpectralVector_tendsto hN m hm hh hk hhcut hc hψcut).inner
      (nativeProbeSpectralVector_tendsto hN n hn hg hl hgcut hb hφcut)
  rw [poincareL2_inner_geometric_kloosterman hN n m (sqrtProfile_continuous hg _)
    (sqrtProfile_continuous hh _) hb hc hφcut hψcut] at hs
  have hdiag : (if n = m then diagonalGram (sqrtProfile g (n.natAbs : ℝ))
      (sqrtProfile h (m.natAbs : ℝ)) else 0) =
      (if n = m then (∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r))) else 0) := by
    by_cases he : n = m
    · subst m
      rw [ite_eq_left rfl, ite_eq_left rfl, diagonalGram_sqrtProfile g h
        (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)]
    · simp only [he, ↓reduceIte]
  rw [hdiag] at hs
  have hmod (q : Modulus N) := modulusGram_scaled_eq_diGeometricProfile n m hn hm g h q.val
    (Nat.pos_of_ne_zero (NeZero.ne q.val))
  simpa only [hmod] using hs

end Erdos287.KuznetsovRadial
