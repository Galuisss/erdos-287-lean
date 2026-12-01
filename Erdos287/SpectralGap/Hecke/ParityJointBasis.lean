import Erdos287.SpectralGap.Hecke.ParityFamily
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare Module.End

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance (N : ℕ) : DecidableEq (SymmetryIndex N → ℂ) := Classical.decEq _

def parityJointSpace {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (χ : SymmetryIndex N → ℂ) : Submodule ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) :=
  ⨅ p, eigenspace (smallEigenSymmetry hN lam h0 hle p).toLinearMap (χ p)

lemma parityJointSpace_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ => parityJointSpace hN lam h0 hle χ)
      (fun χ => (parityJointSpace hN lam h0 hle χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
    (fun p => smallEigenSymmetry_isSymmetric hN lam h0 hle p)

lemma parityJointSpace_isInternal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    DirectSum.IsInternal (parityJointSpace hN lam h0 hle) := by
  classical
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (fun p => smallEigenSymmetry_isSymmetric hN lam h0 hle p)
    (smallEigenSymmetry_pairwise_commute hN lam h0 hle)

def ParityCharacterSupport {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :=
  {χ : SymmetryIndex N → ℂ // parityJointSpace hN lam h0 hle χ ≠ ⊥}

local instance {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    DecidableEq (ParityCharacterSupport hN lam h0 hle) := Classical.decEq _

instance parityCharacterSupport_fintype {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Fintype (ParityCharacterSupport hN lam h0 hle) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (parityJointSpace_orthogonal hN lam h0 hle).independent.fintypeNeBotOfFiniteDimensional

lemma parityCharacterSupport_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ : ParityCharacterSupport hN lam h0 hle =>
      parityJointSpace hN lam h0 hle χ.val)
      (fun χ => (parityJointSpace hN lam h0 hle χ.val).subtypeₗᵢ) := by
  intro χ ψ hne u v
  exact parityJointSpace_orthogonal hN lam h0 hle
    (fun he => hne (Subtype.ext he)) u v

lemma parityCharacterSupport_isInternal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    DirectSum.IsInternal (fun χ : ParityCharacterSupport hN lam h0 hle =>
      parityJointSpace hN lam h0 hle χ.val) := by
  classical
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  apply (parityCharacterSupport_orthogonal hN lam h0 hle).isInternal_iff.mpr
  have hs : (⨆ χ : ParityCharacterSupport hN lam h0 hle,
      parityJointSpace hN lam h0 hle χ.val) = ⊤ := by
    rw [show (⨆ χ : ParityCharacterSupport hN lam h0 hle,
      parityJointSpace hN lam h0 hle χ.val) =
        ⨆ χ, parityJointSpace hN lam h0 hle χ from iSup_ne_bot_subtype _]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
      (fun p => smallEigenSymmetry_isSymmetric hN lam h0 hle p)
      (smallEigenSymmetry_pairwise_commute hN lam h0 hle)
  rw [hs, Submodule.top_orthogonal_eq_bot]

/-- A finite orthonormal basis of the actual original small all-cusp Laplacian eigenspace,
consisting of simultaneous eigenvectors for every native good-prime Hecke operator, Fricke,
and geometric reflection. -/
def parityBasis {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    OrthonormalBasis (Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ))))
      ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (parityCharacterSupport_isInternal hN lam h0 hle).subordinateOrthonormalBasis rfl
    (parityCharacterSupport_orthogonal hN lam h0 hle)

def parityCharacter {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) : SymmetryIndex N → ℂ := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact ((parityCharacterSupport_isInternal hN lam h0 hle).subordinateOrthonormalBasisIndex rfl i
    (parityCharacterSupport_orthogonal hN lam h0 hle)).val

theorem parityBasis_eigen {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : SymmetryIndex N) :
    smallEigenSymmetry hN lam h0 hle p (parityBasis hN lam h0 hle i) =
      parityCharacter hN lam h0 hle i p • parityBasis hN lam h0 hle i := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  have hm := (parityCharacterSupport_isInternal hN lam h0 hle).subordinateOrthonormalBasis_subordinate
    rfl i (parityCharacterSupport_orthogonal hN lam h0 hle)
  change parityBasis hN lam h0 hle i ∈
    parityJointSpace hN lam h0 hle (parityCharacter hN lam h0 hle i) at hm
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf (fun q =>
    eigenspace (smallEigenSymmetry hN lam h0 hle q).toLinearMap
      (parityCharacter hN lam h0 hle i q))).mp hm p)

theorem parityCharacter_real {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (p : SymmetryIndex N) :
    ((parityCharacter hN lam h0 hle i p).re : ℂ) = parityCharacter hN lam h0 hle i p := by
  have he : HasEigenvector (smallEigenSymmetry hN lam h0 hle p).toLinearMap
      (parityCharacter hN lam h0 hle i p) (parityBasis hN lam h0 hle i) :=
    ⟨mem_eigenspace_iff.mpr (parityBasis_eigen hN lam h0 hle i p),
      (parityBasis hN lam h0 hle).orthonormal.ne_zero i⟩
  exact RCLike.conj_eq_iff_re.mp ((smallEigenSymmetry_isSymmetric hN lam h0 hle p).conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector he))

end

end Erdos287.SpectralGap.Hecke
