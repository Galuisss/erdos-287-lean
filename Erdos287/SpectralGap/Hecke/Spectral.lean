module

public import Erdos287.SpectralGap.Hecke.Resolvent
public import Erdos287.KuznetsovRadial.SpectralPackets

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem heckeCorrespondence_mem_surfaceLaplacian_domain {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : (surfaceLaplacian hN).domain) :
    heckeCorrespondence hN hp u.val ∈ (surfaceLaplacian hN).domain := by
  obtain ⟨g, hg⟩ := u.property
  refine ⟨heckeCorrespondence hN hp g, ?_⟩
  exact (surfaceResolvent_heckeCorrespondence hN hp g).trans (congrArg (heckeCorrespondence hN hp) hg)

/-- The native Hecke correspondence preserves the genuine unbounded Laplacian graph. -/
theorem heckeCorrespondence_surfaceLaplacian {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : (surfaceLaplacian hN).domain) :
    surfaceLaplacian hN ⟨heckeCorrespondence hN hp u.val,
      heckeCorrespondence_mem_surfaceLaplacian_domain hN hp u⟩ =
        heckeCorrespondence hN hp (surfaceLaplacian hN u) := by
  let D := surfaceEnergyEmbedding hN
  have hc := D.operator_coordinates u
  change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at hc
  have ht : surfaceResolvent hN (heckeCorrespondence hN hp (surfaceLaplacian hN u) +
      heckeCorrespondence hN hp u.val) = heckeCorrespondence hN hp u.val := by
    rw [← map_add, surfaceResolvent_heckeCorrespondence, hc]
  have hd := D.operator_coordinates
    (⟨heckeCorrespondence hN hp u.val, heckeCorrespondence_mem_surfaceLaplacian_domain hN hp u⟩ :
      (surfaceLaplacian hN).domain)
  exact add_right_cancel ((surfaceResolvent_injective hN) (hd.trans ht.symm))

/-- Every measurable spectral packet of the original PVM commutes with the native Hecke map. -/
theorem surfaceSpectralProjection_heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (heckeCorrespondence hN hp u) =
      heckeCorrespondence hN hp (surfaceSpectralProjection hN B hB u) := by
  exact KuznetsovRadial.surfaceSpectralProjection_commuting hN (heckeCorrespondence hN hp)
    (surfaceResolvent_commute_heckeCorrespondence hN hp) B hB u

end

end Erdos287.SpectralGap.Hecke
