import Erdos287.SpectralGap.FullBand.SpectralAction

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare MaassPoincare.SmallBandCompactness
open KuznetsovRadial SpectralResolution SpectralGap.FullBand
set_option backward.isDefEq.respectTransparency false

/-- Orthogonality to the genuine original eigenvectors removes an entire measurable
subset of a complete finite small band. -/
theorem projection_zero_of_eigengraph_orthogonal {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N))
    (hortho : ∀ lam ∈ B, ∀ v : Lp ℂ 2 (quotientArea N),
      (v, (lam : ℂ) • v) ∈ (surfaceLaplacian hN).graph → inner ℂ v u = 0) :
    surfaceSpectralProjection hN B hB u = 0 := by
  let P := surfaceSpectralProjection hN B hB
  have hfix : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (P u) = P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB)
    simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp, P] using hh.symm
  have hc (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
      (eigenbasis hN hT0 hT).repr (packet hN T (P u)) i = 0 := by
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℂ (eigenbasis hN hT0 hT i).val
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (P u)) = 0
    rw [hfix]
    have hh := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint.isSymmetric
      (eigenbasis hN hT0 hT i).val u
    calc
      inner ℂ (eigenbasis hN hT0 hT i).val (P u) =
          inner ℂ (surfaceSpectralProjection hN B hB (eigenbasis hN hT0 hT i).val) u := hh.symm
      _ = 0 := by
        rw [projection_eigengraph hN (eigenvalues_mem_Icc hN hT0 hT i).1
          _ (eigenbasis_graph hN hT0 hT i) B hB]
        split_ifs with hm
        · exact hortho _ hm _ (eigenbasis_graph hN hT0 hT i)
        · exact inner_zero_left _
  change P u = 0
  rw [← hfix, finite_expansion hN hT0 hT]
  exact Finset.sum_eq_zero (fun i _ => by rw [hc i, zero_smul])

/-- Vanishing of the actual singleton PVM packets removes the entire bad band. -/
theorem projection_zero_of_atoms {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N))
    (hatoms : ∀ lam ∈ B,
      surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) u = 0) :
    surfaceSpectralProjection hN B hB u = 0 := by
  apply projection_zero_of_eigengraph_orthogonal hN hT0 hT B hB hBT u
  intro lam hlam v hg
  have he := projection_eigengraph hN (hBT hlam).1 v hg {lam} (measurableSet_singleton lam)
  simp only [mem_singleton_iff, ite_true] at he
  have hh := (surfaceSpectralProjection_isStarProjection hN {lam}
    (measurableSet_singleton lam)).isSelfAdjoint.isSymmetric v u
  calc
    inner ℂ v u = inner ℂ (surfaceSpectralProjection hN {lam}
        (measurableSet_singleton lam) v) u := congrArg (fun w => inner ℂ w u) he.symm
    _ = inner ℂ v (surfaceSpectralProjection hN {lam}
        (measurableSet_singleton lam) u) := hh
    _ = 0 := by rw [hatoms lam hlam, inner_zero_right]


end
end Erdos287.ClassicalDI.Selberg
