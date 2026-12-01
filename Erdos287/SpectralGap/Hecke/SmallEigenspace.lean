import Erdos287.SpectralGap.Hecke.CuspAction
import Erdos287.SpectralGap.Hecke.Spectral
import Erdos287.SpectralGap.Hecke.SelfAdjoint
import Erdos287.SpectralGap.Hecke.PrimeCommutativity
import Erdos287.SpectralGap.CuspEigenMultiplicity
import Erdos287.TauCetiPort.Smooth.Complementary

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The actual good primes for the original level. -/
def GoodPrime (N : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime N}

/-- Every true small all-cusp Laplacian eigenspace is invariant under the native good-prime
Hecke maps. -/
theorem heckeCorrespondence_mem_allCuspLaplacianEigenSpace {N p : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hpN : p.Coprime N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    heckeCorrespondence hN hp.pos u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, ?_⟩
  · have hh := smooth_mem_allCuspSurfaceSpace hN (smoothHeckeCorrespondence hN hp.pos F)
      (smoothHeckeCorrespondence_allCuspidal hN hp hpN F hc)
    rwa [smoothHeckeCorrespondence_embedding, hF] at hh
  · have hd := LinearPMap.mem_domain_of_mem_graph hu
    have he := ((LinearPMap.image_iff hd).mpr hu).symm
    let v : (surfaceLaplacian hN).domain := ⟨u.val, hd⟩
    have ht := heckeCorrespondence_surfaceLaplacian hN hp.pos v
    have hv : heckeCorrespondence hN hp.pos u.val ∈ (surfaceLaplacian hN).domain :=
      heckeCorrespondence_mem_surfaceLaplacian_domain hN hp.pos v
    apply (LinearPMap.image_iff hv).mp
    change (lam : ℂ) • heckeCorrespondence hN hp.pos u.val = _
    exact (ht.trans (by rw [he, map_smul])).symm

def smallEigenHecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (p : GoodPrime N) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((heckeCorrespondence hN p.property.1.pos).domRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
      (allCuspLaplacianEigenSpace hN (lam : ℂ))
      (heckeCorrespondence_mem_allCuspLaplacianEigenSpace hN p.property.1 p.property.2 lam h0 hle)

lemma smallEigenHecke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    (smallEigenHecke hN lam h0 hle p).toLinearMap.IsSymmetric := by
  intro u v
  exact (heckeCorrespondence_isSelfAdjoint hN p.property.1.pos p.property.2).isSymmetric u.val v.val

lemma smallEigenHecke_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Pairwise (fun p q : GoodPrime N => Commute (smallEigenHecke hN lam h0 hle p).toLinearMap
      (smallEigenHecke hN lam h0 hle q).toLinearMap) := by
  intro p q hpq
  have hn : p.val ≠ q.val := fun he => hpq (Subtype.ext he)
  have hc : p.val.Coprime q.val := (Nat.coprime_primes p.property.1 q.property.1).mpr hn
  have hh := heckeCorrespondence_commute hN p.property.1 q.property.1 p.property.2 q.property.2 hc
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val) hh.eq

end

end Erdos287.SpectralGap.Hecke
