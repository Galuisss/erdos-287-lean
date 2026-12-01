module

public import Erdos287.SpectralGap.CuspSmoothFourier
public import Erdos287.SpectralGap.FormJetGreen

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma coreSmooth_laplacian_representative {N : ℕ} (hN : 0 < N)
    (w : (surfacePositiveCore hN).FormCore) :
    ∃ H : smoothL2Domain N, (surfacePositiveCore hN).coreOperator w = smoothL2Embedding N H ∧
      H.val = hyperbolicLaplacian (FormJet.coreSmooth hN w).val := by
  have ha := poincareCoreGraph_le_actual hN (poincareCoreOperator_mem_graph hN w)
  obtain ⟨F, H, he, hH⟩ := ha
  have hF : F = FormJet.coreSmooth hN w := by
    apply smoothL2Embedding_injective N
    exact (congrArg Prod.fst he).symm.trans (FormJet.coreSmooth_embedding hN w).symm
  refine ⟨H, congrArg Prod.snd he, ?_⟩
  simpa only [hF] using hH

set_option maxHeartbeats 400000 in
/-- Every compact-height zero-frequency test at every actual normalized modular cusp belongs
to the original Friedrichs Laplacian graph, with its genuine one-dimensional Laplacian seed. -/
theorem compactCuspHeightTest_laplacian_graph {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a) :
    (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b),
      cuspHeightTest hN g hb (laplacianHeight 0 φ)
        (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
          (fun y hy => laplacianHeight_support 0 φ hcut hy) b)) ∈ (surfaceLaplacian hN).graph := by
  obtain ⟨P, hE, v, heP, hv, hjet⟩ := compactCuspHeightTest_exists_smoothForm hN g hφ ha hcut hb hba
  rw [← heP]
  apply surface_graph_of_smoothForm_core_pairing hN P hE v (hv.trans heP.symm) hjet
  intro w
  obtain ⟨H, heH, hH⟩ := coreSmooth_laplacian_representative hN w
  rw [heP, heH, inner_compactCuspHeightTest_smooth hN g hφ ha hcut hb hba H]
  rw [← FormJet.coreSmooth_embedding hN w,
    inner_compactCuspHeightTest_smooth hN g (laplacianHeight_contDiff 0 hφ) ha
      (fun y hy => laplacianHeight_support 0 φ hcut hy) hb hba]
  have he : modularCuspChart hN H g = hyperbolicLaplacian
      (modularCuspChart hN (FormJet.coreSmooth hN w) g) := by
    funext z
    rw [modularCuspChart_laplacian]
    exact congrFun hH (g • (widthDilation hN • z))
  rw [he]
  exact (periodic_zeroMode_height_green
    (modularCuspChart_coordinateSmooth hN (FormJet.coreSmooth hN w) g)
    (modularCuspChart_periodic hN (FormJet.coreSmooth hN w) g) hφ ha hcut).symm

end

end Erdos287.SpectralGap
