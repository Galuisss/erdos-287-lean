import Erdos287.SpectralGap.Residual.EigenCoefficients
import Erdos287.SpectralGap.Hecke.SmallEigenspace
import Erdos287.SpectralGap.FullBand.SpectralAction
import Erdos287.SpectralGap.OldNew.CommutingExtraction

namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A prime integral branch has exactly the two usual positive rational height scales. -/
theorem prime_upper_scale_cases {p : ℕ} (hp : p.Prime) (U : TauCetiPort.Hecke.UpperIntegral p) :
    U.affineScale = (p : ℚ) ∨ U.affineScale = (p : ℚ)⁻¹ := by
  have hdvd : U.a ∣ p := ⟨U.d, U.det.symm⟩
  rcases hp.eq_one_or_self_of_dvd U.a hdvd with h | h
  · right
    have hd : U.d = p := by simpa only [h, one_mul] using U.det
    simp [TauCetiPort.Hecke.UpperIntegral.affineScale, h, hd]
  · left
    have hd : U.d = 1 := by
      have he := U.det
      rw [h] at he
      exact (Nat.mul_left_cancel hp.pos (he.trans (Nat.mul_one p).symm))
    simp [TauCetiPort.Hecke.UpperIntegral.affineScale, h, hd]

lemma hecke_mem_originalEigenSpace {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (lam : ℂ) (u : originalEigenSpace hN lam) :
    heckeCorrespondence hN hp u.val ∈ originalEigenSpace hN lam := by
  have hd := heckeCorrespondence_mem_surfaceLaplacian_domain hN hp (eigenDomain hN lam u)
  apply (LinearPMap.image_iff hd).mp
  have he := heckeCorrespondence_surfaceLaplacian hN hp (eigenDomain hN lam u)
  rw [eigenDomain_eigen, map_smul] at he
  exact he.symm

def originalEigenHecke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (lam : ℂ) :
    originalEigenSpace hN lam →L[ℂ] originalEigenSpace hN lam :=
  ((heckeCorrespondence hN hp).domRestrict _).codRestrict _
    (hecke_mem_originalEigenSpace hN hp lam)

/-- The actual original residual eigenspace is preserved by every native good-prime Hecke map. -/
theorem hecke_mem_residualEigenSpace {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : residualEigenSpace hN (lam : ℂ)) :
    heckeCorrespondence hN hp.pos u.val ∈ residualEigenSpace hN (lam : ℂ) := by
  have hg := hecke_mem_originalEigenSpace hN hp.pos (lam : ℂ) ⟨u.val, u.property.1⟩
  refine ⟨hg, (Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro v hv
  let P := surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
  have hTu : P (heckeCorrespondence hN hp.pos u.val) = heckeCorrespondence hN hp.pos u.val := by
    simpa only [mem_singleton_iff, ite_true, LinearMap.id_apply] using
      FullBand.projection_eigengraph hN h0 (heckeCorrespondence hN hp.pos u.val) hg
        {lam} (measurableSet_singleton lam)
  have hvP : P v ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) :=
    ⟨surfaceSpectralProjection_mem_allCuspSurfaceSpace hN _ _ v hv,
      surfaceSpectralProjection_singleton_graph hN lam v⟩
  have hTv : heckeCorrespondence hN hp.pos (P v) ∈ allCuspSurfaceSpace hN :=
    (heckeCorrespondence_mem_allCuspLaplacianEigenSpace hN hp hpN lam h0 hle ⟨P v, hvP⟩).1
  calc
    inner ℂ v (heckeCorrespondence hN hp.pos u.val) =
        inner ℂ v (P (heckeCorrespondence hN hp.pos u.val)) := congrArg (inner ℂ v) hTu.symm
    _ = inner ℂ (P v) (heckeCorrespondence hN hp.pos u.val) :=
      ((surfaceSpectralProjection_isStarProjection hN _ _).isSelfAdjoint.isSymmetric _ _).symm
    _ = inner ℂ (heckeCorrespondence hN hp.pos (P v)) u.val :=
      (heckeCorrespondence_isSelfAdjoint hN hp.pos hpN).isSymmetric _ _ |>.symm
    _ = 0 := Submodule.inner_right_of_mem_orthogonal hTv u.property.2

def residualEigenHecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (p : GoodPrime N) : residualEigenSpace hN (lam : ℂ) →L[ℂ] residualEigenSpace hN (lam : ℂ) :=
  ((heckeCorrespondence hN p.property.1.pos).domRestrict _).codRestrict _
    (hecke_mem_residualEigenSpace hN p.property.1 p.property.2 lam h0 hle)

lemma residualEigenHecke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    (residualEigenHecke hN lam h0 hle p).toLinearMap.IsSymmetric := by
  intro u v
  exact (heckeCorrespondence_isSelfAdjoint hN p.property.1.pos p.property.2).isSymmetric u.val v.val

lemma residualEigenHecke_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    Pairwise (fun p q : GoodPrime N => Commute (residualEigenHecke hN lam h0 hle p).toLinearMap
      (residualEigenHecke hN lam h0 hle q).toLinearMap) := by
  intro p q hpq
  have hn : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  have hc := heckeCorrespondence_commute hN p.property.1 q.property.1 p.property.2 q.property.2
    ((Nat.coprime_primes p.property.1 q.property.1).mpr hn)
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun T : Lp ℂ 2 (quotientArea N) →L[ℂ] _ => T u.val) hc.eq

/-- The concrete finite arithmetic action on the actual cusp constant-term coefficients. -/
def finiteCuspHecke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (r : ℝ) :
    (CongruenceCoset N → ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) where
  toFun c q := (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
    c (congruenceClass (N := N) (effectiveProjection
      (primeCuspTarget hp (cuspChartRepresentative q) i))) *
      ZeroMode.power (1 / 2 - r) ((primeCuspUpper hp (cuspChartRepresentative q) i).affineScale : ℝ)
  map_add' c d := by
    funext q
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a c := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

/-- The finite matrix is the actual Hecke action on the original means, without a cusp assumption. -/
theorem smoothCuspCoefficients_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    smoothCuspCoefficients hN (smoothHeckeCorrespondence hN hp.pos F) =
      finiteCuspHecke hN hp.pos r (smoothCuspCoefficients hN F) := by
  funext q
  change cuspMeanCoefficient hN (smoothHeckeCorrespondence hN hp.pos F) (cuspChartRepresentative q) = _
  rw [smoothHecke_cuspMeanCoefficient hN hp hpN F hr hF]
  simp only [cuspMeanCoefficient_eq_finite hN F]
  rfl

lemma eigenSmooth_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    eigenSmooth hN lam h0 hle (originalEigenHecke hN hp.pos (lam : ℂ) u) =
      smoothHeckeCorrespondence hN hp.pos (eigenSmooth hN lam h0 hle u) := by
  apply smoothL2Embedding_injective N
  rw [eigenSmooth_embedding, smoothHeckeCorrespondence_embedding, eigenSmooth_embedding]
  rfl

/-- Exact intertwining of the original small eigenspace with its finite arithmetic mean matrix. -/
theorem eigenCuspCoefficients_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    eigenCuspCoefficients hN lam h0 hlt.le (originalEigenHecke hN hp.pos (lam : ℂ) u) =
      finiteCuspHecke hN hp.pos (TauCetiPort.Smooth.complementaryOrder lam)
        (eigenCuspCoefficients hN lam h0 hlt.le u) := by
  change smoothCuspCoefficients hN (eigenSmooth hN lam h0 hlt.le _) = _
  rw [eigenSmooth_hecke hN hp hpN]
  apply smoothCuspCoefficients_hecke hN hp hpN _
    (r := TauCetiPort.Smooth.complementaryOrder lam) (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
  intro z
  rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
  exact eigenSmooth_laplacian hN lam h0 hlt.le u z

/-- A nonzero original residual eigenspace supplies a genuine simultaneous Hecke eigenvector
whose finite actual cusp-mean vector is nonzero. -/
theorem exists_residual_jointEigenvector {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) (hne : residualEigenSpace hN (lam : ℂ) ≠ ⊥) :
    ∃ (χ : GoodPrime N → ℂ) (u : residualEigenSpace hN (lam : ℂ)),
      u.val ≠ 0 ∧ residualCuspCoefficients hN lam h0 hlt.le u ≠ 0 ∧
        ∀ p, heckeCorrespondence hN p.property.1.pos u.val = χ p • u.val := by
  letI := finiteDimensional_residualEigenSpace hN lam h0 hlt
  letI : Nontrivial (residualEigenSpace hN (lam : ℂ)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨χ, u, hu, he⟩ := OldNew.exists_complex_joint_eigenvector
    (fun p => (residualEigenHecke hN lam h0 hlt.le p).toLinearMap)
    (residualEigenHecke_pairwise_commute hN lam h0 hlt.le)
  refine ⟨χ, u, fun h => hu (Subtype.ext h), ?_, fun p => congrArg Subtype.val (he p)⟩
  intro hz
  apply hu
  apply residualCuspCoefficients_injective hN lam h0 hlt
  simpa only [map_zero] using hz

end

end Erdos287.SpectralGap.Residual
