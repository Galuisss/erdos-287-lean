module

public import Erdos287.MaassPoincare.SmallBandCompactness.GlobalHardy
public import Erdos287.MaassPoincare.SmallBandCompactness.CoreRestriction

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Sharp cusp coercivity extends to the entire original completed Friedrichs form domain. -/
theorem surfaceForm_hardy {N : ℕ} (hN : 0 < N) (v : SurfaceFormDomain hN) :
    ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤
      4 * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) +
      6 * ‖surfaceFormCoreRestriction hN (congruenceCore N 4)
        (isCompact_congruenceCore hN 4).measurableSet v‖ ^ 2 := by
  let K := congruenceCore N (4 : ℝ)
  let R := surfaceFormCoreRestriction hN K (isCompact_congruenceCore hN 4).measurableSet
  change ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤
    4 * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) + 6 * ‖R v‖ ^ 2
  refine UniformSpace.Completion.denseRange_coe.induction_on v ?_ ?_
  · apply isClosed_le <;> fun_prop
  · intro w
    let F := FormJet.coreSmooth hN w
    have hE := FormJet.coreSmooth_energy hN w
    have hvalue : smoothL2Embedding N F =
        (surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN) := by
      rw [FormJet.coreSmooth_embedding]
      exact ((surfacePositiveCore hN).inclusion_coe w).symm
    have hmass : ‖(surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN)‖ ^ 2 =
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
      rw [← hvalue, smoothL2Embedding_norm_sq_integral]
    have hform : ‖(w : SurfaceFormDomain hN)‖ ^ 2 =
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) +
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
      have hh := FormJet.coreSmooth_norm_sq hN w
      rw [smoothL2Embedding_norm_sq_integral] at hh
      simpa only [UniformSpace.Completion.norm_coe] using hh
    have hlocal : ‖R (w : SurfaceFormDomain hN)‖ ^ 2 =
        ∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
      change ‖domainCoreCut hN K _ (surfaceDomainInclusion N
        ((surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN)))‖ ^ 2 = _
      rw [← hvalue, surfaceDomainInclusion_smooth]
      exact domainCoreCut_smooth_norm_sq hN F K _
    have hh := smooth_global_hardy hN F hE
    change _ ≤ _ + 6 * (∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2) at hh
    rw [← hmass, ← hlocal] at hh
    linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
