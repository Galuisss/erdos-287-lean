import Erdos287.SpectralGap.Hecke.ReflectionCusp
import Erdos287.SpectralGap.Hecke.FrickeEigenspace

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem reflection_mem_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : allCuspLaplacianEigenSpace hN (lam : ℂ)) :
    Reflection.unitary N u.val ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) := by
  have hu : (u.val, (lam : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph := u.property.2
  obtain ⟨F, hF⟩ := TauCetiPort.Smooth.surface_eigengraph_exists_smooth hN u.val lam h0 hle hu
  have hc : IsAllCuspidal hN F := (smooth_mem_allCuspSurfaceSpace_iff hN F).mp (hF ▸ u.property.1)
  refine ⟨?_, ?_⟩
  · have hh := smooth_mem_allCuspSurfaceSpace hN (Reflection.smoothReflection F)
      (smoothReflection_allCuspidal hN F hc)
    rwa [Reflection.smoothReflection_embedding, hF] at hh
  · have hd := LinearPMap.mem_domain_of_mem_graph hu
    have he := ((LinearPMap.image_iff hd).mpr hu).symm
    let v : (surfaceLaplacian hN).domain := ⟨u.val, hd⟩
    have ht := Reflection.surfaceLaplacian_reflection hN v
    have hv := Reflection.reflection_mem_surfaceLaplacian_domain hN v
    apply (LinearPMap.image_iff hv).mp
    change (lam : ℂ) • Reflection.unitary N u.val = _
    exact (ht.trans (by rw [he, map_smul])).symm

def smallEigenReflection {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ] allCuspLaplacianEigenSpace hN (lam : ℂ) :=
  ((Reflection.operator N).domRestrict (allCuspLaplacianEigenSpace hN (lam : ℂ))).codRestrict
    (allCuspLaplacianEigenSpace hN (lam : ℂ)) (reflection_mem_allCuspLaplacianEigenSpace hN lam h0 hle)

lemma smallEigenReflection_involutive {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Function.Involutive (smallEigenReflection hN lam h0 hle) := by
  intro u
  apply Subtype.ext
  exact Reflection.unitary_involutive (N := N) u.val

lemma smallEigenReflection_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : (smallEigenReflection hN lam h0 hle).toLinearMap.IsSymmetric := by
  intro u v
  exact (Reflection.operator_isSelfAdjoint N).isSymmetric u.val v.val

lemma smallEigenReflection_commute_Hecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    Commute (smallEigenReflection hN lam h0 hle).toLinearMap (smallEigenHecke hN lam h0 hle p).toLinearMap := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val)
    (Reflection.heckeCorrespondence_commute_operator hN p.property.1.pos).eq.symm

lemma smallEigenReflection_commute_Fricke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Commute (smallEigenReflection hN lam h0 hle).toLinearMap (smallEigenFricke hN lam h0 hle).toLinearMap := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u.val)
    (Reflection.frickeOperator_commute_operator hN).eq.symm

end

end Erdos287.SpectralGap.Hecke
