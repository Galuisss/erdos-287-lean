import Erdos287.SpectralGap.Hecke.SmallEigenspace
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare Module.End

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance (N : ℕ) : DecidableEq (GoodPrime N → ℂ) := Classical.decEq _

def smallEigenJointSpace {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (χ : GoodPrime N → ℂ) : Submodule ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) :=
  ⨅ p, eigenspace (smallEigenHecke hN lam h0 hle p).toLinearMap (χ p)

lemma smallEigenJointSpace_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ => smallEigenJointSpace hN lam h0 hle χ)
      (fun χ => (smallEigenJointSpace hN lam h0 hle χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
    (fun p => smallEigenHecke_isSymmetric hN lam h0 hle p)

lemma smallEigenJointSpace_isInternal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    DirectSum.IsInternal (smallEigenJointSpace hN lam h0 hle) := by
  classical
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (fun p => smallEigenHecke_isSymmetric hN lam h0 hle p)
    (smallEigenHecke_pairwise_commute hN lam h0 hle)

def SmallEigenCharacter {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :=
  {χ : GoodPrime N → ℂ // smallEigenJointSpace hN lam h0 hle χ ≠ ⊥}

local instance {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    DecidableEq (SmallEigenCharacter hN lam h0 hle) := Classical.decEq _

instance smallEigenCharacter_fintype {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Fintype (SmallEigenCharacter hN lam h0 hle) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (smallEigenJointSpace_orthogonal hN lam h0 hle).independent.fintypeNeBotOfFiniteDimensional

lemma smallEigenCharacter_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ : SmallEigenCharacter hN lam h0 hle =>
      smallEigenJointSpace hN lam h0 hle χ.val)
      (fun χ => (smallEigenJointSpace hN lam h0 hle χ.val).subtypeₗᵢ) := by
  intro χ ψ hne u v
  exact smallEigenJointSpace_orthogonal hN lam h0 hle
    (fun he => hne (Subtype.ext he)) u v

lemma smallEigenCharacter_isInternal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    DirectSum.IsInternal (fun χ : SmallEigenCharacter hN lam h0 hle =>
      smallEigenJointSpace hN lam h0 hle χ.val) := by
  classical
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  apply (smallEigenCharacter_orthogonal hN lam h0 hle).isInternal_iff.mpr
  have hs : (⨆ χ : SmallEigenCharacter hN lam h0 hle,
      smallEigenJointSpace hN lam h0 hle χ.val) = ⊤ := by
    rw [show (⨆ χ : SmallEigenCharacter hN lam h0 hle,
      smallEigenJointSpace hN lam h0 hle χ.val) =
        ⨆ χ, smallEigenJointSpace hN lam h0 hle χ from iSup_ne_bot_subtype _]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
      (fun p => smallEigenHecke_isSymmetric hN lam h0 hle p)
      (smallEigenHecke_pairwise_commute hN lam h0 hle)
  rw [hs, Submodule.top_orthogonal_eq_bot]

/-- A finite orthonormal basis of the actual original small all-cusp Laplacian eigenspace,
consisting of simultaneous eigenvectors for every native good-prime Hecke operator. -/
def smallEigenHeckeBasis {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    OrthonormalBasis (Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ))))
      ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (smallEigenCharacter_isInternal hN lam h0 hle).subordinateOrthonormalBasis rfl
    (smallEigenCharacter_orthogonal hN lam h0 hle)

def smallEigenHeckeCharacter {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) : GoodPrime N → ℂ := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact ((smallEigenCharacter_isInternal hN lam h0 hle).subordinateOrthonormalBasisIndex rfl i
    (smallEigenCharacter_orthogonal hN lam h0 hle)).val

theorem smallEigenHeckeBasis_eigen {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : GoodPrime N) :
    smallEigenHecke hN lam h0 hle p (smallEigenHeckeBasis hN lam h0 hle i) =
      smallEigenHeckeCharacter hN lam h0 hle i p • smallEigenHeckeBasis hN lam h0 hle i := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  have hm := (smallEigenCharacter_isInternal hN lam h0 hle).subordinateOrthonormalBasis_subordinate
    rfl i (smallEigenCharacter_orthogonal hN lam h0 hle)
  change smallEigenHeckeBasis hN lam h0 hle i ∈
    smallEigenJointSpace hN lam h0 hle (smallEigenHeckeCharacter hN lam h0 hle i) at hm
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf (fun q =>
    eigenspace (smallEigenHecke hN lam h0 hle q).toLinearMap
      (smallEigenHeckeCharacter hN lam h0 hle i q))).mp hm p)

theorem smallEigenHeckeBasis_native_eigen {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : GoodPrime N) :
    heckeCorrespondence hN p.property.1.pos (smallEigenHeckeBasis hN lam h0 hle i).val =
      smallEigenHeckeCharacter hN lam h0 hle i p • (smallEigenHeckeBasis hN lam h0 hle i).val :=
  congrArg Subtype.val (smallEigenHeckeBasis_eigen hN lam h0 hle i p)

theorem smallEigenHeckeCharacter_real {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : GoodPrime N) :
    ((smallEigenHeckeCharacter hN lam h0 hle i p).re : ℂ) = smallEigenHeckeCharacter hN lam h0 hle i p := by
  have he : HasEigenvector (smallEigenHecke hN lam h0 hle p).toLinearMap
      (smallEigenHeckeCharacter hN lam h0 hle i p) (smallEigenHeckeBasis hN lam h0 hle i) :=
    ⟨mem_eigenspace_iff.mpr (smallEigenHeckeBasis_eigen hN lam h0 hle i p),
      (smallEigenHeckeBasis hN lam h0 hle).orthonormal.ne_zero i⟩
  exact RCLike.conj_eq_iff_re.mp ((smallEigenHecke_isSymmetric hN lam h0 hle p).conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector he))

end

end Erdos287.SpectralGap.Hecke
