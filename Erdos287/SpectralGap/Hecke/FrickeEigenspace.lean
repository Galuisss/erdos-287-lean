import Erdos287.SpectralGap.Hecke.NormalizerSpectral
import Erdos287.SpectralGap.Hecke.JointEigenbasis

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem frickeUnitary_mem_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    frickeUnitary hN u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, normalizerUnitary_eigengraph (frickeData N) hN zero_lt_one (Nat.mul_one N) hN _ _ hu⟩
  have hh := smooth_mem_allCuspSurfaceSpace hN (smoothFricke hN F) (smoothFricke_allCuspidal hN F hc)
  rwa [smoothFricke_embedding, hF] at hh

def smallEigenFricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((frickeOperator hN).domRestrict (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ))
      (frickeUnitary_mem_allCuspLaplacianEigenSpace hN lam h0 hle)

lemma smallEigenFricke_involutive {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Function.Involutive (smallEigenFricke hN lam h0 hle) := by
  intro u
  apply Subtype.ext
  exact frickeUnitary_involutive hN u.val

lemma smallEigenFricke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : (smallEigenFricke hN lam h0 hle).toLinearMap.IsSymmetric := by
  intro u v
  exact (frickeOperator_isSelfAdjoint hN).isSymmetric u.val v.val

lemma smallEigenFricke_commute_Hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    Commute (smallEigenFricke hN lam h0 hle).toLinearMap (smallEigenHecke hN lam h0 hle p).toLinearMap := by
  have hh := heckeCorrespondence_commute_fricke hN p.property.1.pos p.property.2
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val) hh.eq.symm

end

end Erdos287.SpectralGap.Hecke
