import Erdos287.KuznetsovRadial.DIGramSpectral
import Erdos287.MaassPoincare.RealGeometricProfile
import Erdos287.SpectralProbe.CuspBandCalculus

/-! The actual native product spectral trace between infinity and a distinct normalized cusp. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution PoincareBound
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem nativeK_mixed_scaled_gram {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u) (nativeProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm h))
      (nativeProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn g)) atTop
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) *
          ((1 / mixedRealModulus q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
            (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  have hnlim := nativeProbeSpectralVector_tendsto (Nat.mul_pos (by omega : 0 < u) hv) n hn hg hl hgcut hb hφcut
  have hmlim := nativeProbeSpectralVector_tendsto (Nat.mul_pos (by omega : 0 < u) hv) m hm hh hk hhcut hc hψcut
  have hU : Tendsto (fun j : ℕ => CuspTransport.unitary w (by omega : 0 < u)
      (nativeProbeSpectralVector (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm h)) atTop
      (𝓝 (CuspTransport.unitary w (by omega : 0 < u)
        (poincareL2 (Nat.mul_pos (by omega : 0 < u) hv) m (sqrtProfile_continuous hh _) hc hψcut))) := by
    exact ((CuspTransport.unitary w (by omega : 0 < u)).continuous.tendsto
      (poincareL2 (Nat.mul_pos (by omega : 0 < u) hv) m (sqrtProfile_continuous hh _) hc hψcut)).comp hmlim
  have hs := hU.inner (𝕜 := ℂ) hnlim
  rw [poincareL2_inner_mixed_geometric w hu hv n m (sqrtProfile_continuous hg _)
    (sqrtProfile_continuous hh _) hb hc hφcut hψcut] at hs
  have hmod (q : MixedModulus u v) := realModulusGram_scaled_eq_diGeometricProfile n m hn hm g h
    (mixedRealModulus q) (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q))
  simpa only [hmod] using hs

lemma mixed_nativeProbe_gram_pairing {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (T : ℝ) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (g h : ℝ → ℂ) :
    inner ℂ (CuspTransport.unitary w hu (nativeProbeSpectralVector (Nat.mul_pos hu hv) T m hm h))
      (nativeProbeSpectralVector (Nat.mul_pos hu hv) T n hn g) =
    inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T)) g h)
        (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn)) := by
  have hmove : complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (nativeProbeProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T)) h)
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm)) =
    CuspTransport.unitary w hu (nativeProbeSpectralVector (Nat.mul_pos hu hv) T m hm h) :=
    band_complexContinuousCalculus_unitary w hu hv T (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T) _ _
  rw [← hmove]
  exact complexContinuousCalculus_gram _ _ _ _ _ _

theorem nativeDI_mixed_product_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, sqrtProfile h (m.natAbs : ℝ) y ≠ 0 → c ≤ y ∧ y ≤ C) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u) (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) g h)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn))) atTop
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) *
          ((1 / mixedRealModulus q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
            (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  have hs := nativeK_mixed_scaled_gram w hu hv n m hn hm hg hh hl hk hgcut hhcut hb hc hφcut hψcut
  simpa only [mixed_nativeProbe_gram_pairing w (by omega : 0 < u) hv] using hs

end
end Erdos287.SpectralProbe
