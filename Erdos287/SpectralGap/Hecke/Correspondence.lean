module

public import Erdos287.SpectralGap.Hecke.DilationPullback

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The normalized actual Hecke correspondence on the original surface Hilbert space: pull
back along the dilation degeneracy cover and transfer along the identity degeneracy cover. -/
def heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint.comp (dilationPullback hN hp)

theorem heckeCorrespondence_inner {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (heckeCorrespondence hN hp v) = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      inner ℂ (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) (dilationPullback hN hp v) := by
  rw [heckeCorrespondence, ContinuousLinearMap.smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

lemma hecke_pairing_integrable {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u v : Lp ℂ 2 (quotientArea N)) :
    Integrable (fun q : CongruenceSurface (N * p) =>
      surfaceL2MeasurableRep v (dilationCover hp q) *
        conj (surfaceL2MeasurableRep u (levelCover (dvd_mul_right N p) q))) (quotientArea (N * p)) := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) (dilationPullback hN hp v)).congr
  filter_upwards [levelPullback_coe_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) u,
    dilationPullback_coe_ae hN hp v] with q hu hv
  rw [RCLike.inner_apply, hu, hv]
  rfl

/-- The original Hilbert correspondence has the exact actual finite-cover pairing integral,
valid for arbitrary original quotient `L²` vectors. -/
theorem heckeCorrespondence_pairing_integral {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (heckeCorrespondence hN hp v) = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      ∫ q : CongruenceSurface (N * p),
        surfaceL2MeasurableRep v (dilationCover hp q) *
          conj (surfaceL2MeasurableRep u (levelCover (dvd_mul_right N p) q)) ∂quotientArea (N * p) := by
  rw [heckeCorrespondence_inner, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [levelPullback_coe_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) u,
    dilationPullback_coe_ae hN hp v] with q hu hv
  rw [RCLike.inner_apply, hu, hv]
  rfl

end

end Erdos287.SpectralGap.Hecke
