import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalSmoothingBound
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order sharedShortSquaredKernelSource

theorem sharedShortNatSquaredSource_wide_box_le_two_smoothed
    {D₀ C : ℝ} (hD₀ : 0 < D₀) (hC : 0 < C) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (Rphys : Finset ℕ) (Cphys : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hRphys : ∀ r ∈ Rphys, D₀ ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D₀)
    (hCphys : ∀ c ∈ Cphys, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r ∈ Rphys, ∑ c ∈ Cphys, sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale) ≤
      ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ C u.toPNat' v.toPNat' K W (typeISecondCompactPNats C) Ns Hs (base * J) J β τ x y scale‖ +
      ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ (2 * C) u.toPNat' v.toPNat' K W (typeISecondCompactPNats (2 * C)) Ns Hs (base * J) J β τ x y scale‖ := by
  have hu' := PNat.toPNat'_coe hu
  have hv' := PNat.toPNat'_coe hv
  have he : (∑ r ∈ Rphys, ∑ c ∈ Cphys, sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale) =
      ∑ r ∈ Rphys, ∑ c ∈ Cphys,
        (sharedShortSquaredKernelSource c v.toPNat' u r Ns Hs (base * J) J β τ x y scale).re := by
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro c hc
    simpa only [hv'] using sharedShortNatSquaredSource_eq c v.toPNat' u r Ns Hs base J β τ x y scale
  rw [he]
  simpa only [hu'] using sharedShortSquaredKernelSource_wide_box_le_two_smoothed_norm hD₀ hC
    u.toPNat' v.toPNat' Rphys Cphys Ns Hs K W base J hbase hJ β τ x y scale hRphys hCphys hK hW

end
end Erdos287.PairPrimeMoment
