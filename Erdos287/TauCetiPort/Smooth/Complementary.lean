import Erdos287.TauCetiPort.Smooth.OriginalRepresentative

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare

noncomputable section

/-- The actual complementary parameter determined by the original Laplacian eigenvalue. -/
def complementaryOrder (lam : ℝ) : ℝ := Real.sqrt (1 / 4 - lam)

lemma complementaryOrder_nonneg (lam : ℝ) : 0 ≤ complementaryOrder lam := Real.sqrt_nonneg _

lemma complementaryOrder_le_one {lam : ℝ} (hlam : 0 ≤ lam) : complementaryOrder lam ≤ 1 := by
  unfold complementaryOrder
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · nlinarith

lemma complementaryOrder_eigenvalue {lam : ℝ} (hlam : lam ≤ 1 / 4) :
    1 / 4 - complementaryOrder lam ^ 2 = lam := by
  rw [complementaryOrder, Real.sq_sqrt (sub_nonneg.mpr hlam)]
  ring

/-- Automatic smooth automorphic representative of a genuine original surface eigenvector at any
nonnegative eigenvalue up to one quarter. -/
def smallEigenvectorSmoothRepresentative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) : smoothL2Domain N :=
  originalEigenvectorSmoothRepresentative hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) (by rwa [complementaryOrder_eigenvalue hlam])

/-- The automatic representative has exactly the original quotient Hilbert-space value. -/
theorem smallEigenvectorSmoothRepresentative_embedding {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) :
    smoothL2Embedding N (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig) = u.val :=
  originalEigenvectorSmoothRepresentative_embedding hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) (by rwa [complementaryOrder_eigenvalue hlam])

/-- Genuine smooth representatives exist directly for the original unbounded eigengraph. -/
theorem surface_eigengraph_exists_smooth {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ F : smoothL2Domain N, smoothL2Embedding N F = u := by
  have hd := LinearPMap.mem_domain_of_mem_graph heig
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr heig).symm
  exact ⟨smallEigenvectorSmoothRepresentative hN ⟨u, hd⟩ lam hlam0 hlam he,
    smallEigenvectorSmoothRepresentative_embedding hN ⟨u, hd⟩ lam hlam0 hlam he⟩

end

end Erdos287.TauCetiPort.Smooth
