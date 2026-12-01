import Erdos287.KuznetsovRadial.MixedSingletonLimits

/-! Actual ordinary-cusp singleton coefficient pairs in the complete cutoff/band interchange. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem ordinary_singleton_di_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical D)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := diBandPairing_tendsto_of_cutoff_trace hN g hY hl hlower {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [cutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [diBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end Erdos287.KuznetsovRadial
