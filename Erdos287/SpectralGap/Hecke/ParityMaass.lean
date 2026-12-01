import Erdos287.SpectralGap.Hecke.ParityNative
import Erdos287.TauCetiPort.Smooth.ClassicalEquation

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def parityBasisDomain {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) : (surfaceLaplacian hN).domain :=
  ⟨(parityBasis hN lam h0 hle i).val,
    LinearPMap.mem_domain_of_mem_graph (parityBasis hN lam h0 hle i).property.2⟩

lemma parityBasisDomain_eigen {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    surfaceLaplacian hN (parityBasisDomain hN lam h0 hle i) =
      (lam : ℂ) • (parityBasisDomain hN lam h0 hle i).val :=
  ((LinearPMap.image_iff (parityBasisDomain hN lam h0 hle i).property).mpr
    (parityBasis hN lam h0 hle i).property.2).symm

/-- Actual smooth Maass representatives of the original simultaneous Hecke--Fricke--reflection basis. -/
def paritySmoothBasis {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) : smoothL2Domain N :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN (parityBasisDomain hN lam h0 hle i)
    lam h0 hle (parityBasisDomain_eigen hN lam h0 hle i)

theorem paritySmoothBasis_embedding {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    smoothL2Embedding N (paritySmoothBasis hN lam h0 hle i) = (parityBasis hN lam h0 hle i).val :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding hN (parityBasisDomain hN lam h0 hle i)
    lam h0 hle (parityBasisDomain_eigen hN lam h0 hle i)

theorem paritySmoothBasis_allCuspidal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    IsAllCuspidal hN (paritySmoothBasis hN lam h0 hle i) := by
  apply (smooth_mem_allCuspSurfaceSpace_iff hN _).mp
  rw [paritySmoothBasis_embedding]
  exact (parityBasis hN lam h0 hle i).property.1

theorem paritySmoothBasis_laplacian {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (z : UpperHalfPlane) :
    hyperbolicLaplacian (paritySmoothBasis hN lam h0 hle i).val z =
      (lam : ℂ) * (paritySmoothBasis hN lam h0 hle i).val z :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_laplacian hN
    (parityBasisDomain hN lam h0 hle i) lam h0 hle (parityBasisDomain_eigen hN lam h0 hle i) z

theorem paritySmoothBasis_hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : GoodPrime N) :
    TauCetiPort.Hecke.normalisedPrimeFunction p.property.1.pos (paritySmoothBasis hN lam h0 hle i).val =
      fun z => parityCharacter hN lam h0 hle i (.inl p) * (paritySmoothBasis hN lam h0 hle i).val z := by
  let F := paritySmoothBasis hN lam h0 hle i
  have he : smoothHeckeCorrespondence hN p.property.1.pos F = parityCharacter hN lam h0 hle i (.inl p) • F := by
    apply smoothL2Embedding_injective N
    rw [smoothHeckeCorrespondence_embedding, map_smul, paritySmoothBasis_embedding]
    exact parityBasis_hecke hN lam h0 hle i p
  exact (smoothHeckeCorrespondence_val hN p.property.1 p.property.2 F).symm.trans (congrArg Subtype.val he)

/-- The simultaneous original Maass basis obeys the genuine pointwise Fricke equation. -/
theorem paritySmoothBasis_fricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (z : UpperHalfPlane) :
    (paritySmoothBasis hN lam h0 hle i).val ((frickeData N).element hN • z) =
      parityCharacter hN lam h0 hle i (.inr false) * (paritySmoothBasis hN lam h0 hle i).val z := by
  let F := paritySmoothBasis hN lam h0 hle i
  have he : smoothFricke hN F = parityCharacter hN lam h0 hle i (.inr false) • F := by
    apply smoothL2Embedding_injective N
    rw [smoothFricke_embedding, map_smul, paritySmoothBasis_embedding]
    exact parityBasis_fricke hN lam h0 hle i
  have hh := congrArg (fun G : smoothL2Domain N => G.val z) he
  change (normalizerSmoothPullback (frickeData N) hN (Nat.mul_one N) F).val z =
    parityCharacter hN lam h0 hle i (.inr false) * F.val z at hh
  rw [normalizerSmoothPullback_val] at hh
  exact hh

theorem paritySmoothBasis_reflection {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ))))
    (z : UpperHalfPlane) :
    (paritySmoothBasis hN lam h0 hle i).val (Reflection.halfPlane z) =
      parityCharacter hN lam h0 hle i (.inr true) * (paritySmoothBasis hN lam h0 hle i).val z := by
  let F := paritySmoothBasis hN lam h0 hle i
  have he : Reflection.smoothReflection F = parityCharacter hN lam h0 hle i (.inr true) • F := by
    apply smoothL2Embedding_injective N
    rw [Reflection.smoothReflection_embedding, map_smul, paritySmoothBasis_embedding]
    exact parityBasis_reflection hN lam h0 hle i
  exact congrArg (fun G : smoothL2Domain N => G.val z) he

theorem paritySmoothBasis_orthonormal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Orthonormal ℂ (fun i => smoothL2Embedding N (paritySmoothBasis hN lam h0 hle i)) := by
  simp_rw [paritySmoothBasis_embedding]
  exact (parityBasis hN lam h0 hle).orthonormal.comp_linearIsometry
    (allCuspLaplacianEigenSpace hN (lam : ℂ)).subtypeₗᵢ

end

end Erdos287.SpectralGap.Hecke
