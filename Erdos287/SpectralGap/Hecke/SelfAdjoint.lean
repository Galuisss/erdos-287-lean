module

public import Erdos287.SpectralGap.Hecke.SmoothAction
public import Erdos287.TauCetiPort.Hecke.AtkinLehner

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma surfaceL2Lift_injective_ae {N : ℕ} (u v : Lp ℂ 2 (quotientArea N))
    (h : surfaceL2Lift u =ᵐ[volume] surfaceL2Lift v) : u = v := by
  apply ext_inner_left ℂ
  intro w
  rw [surface_inner_eq_lift_integral, surface_inner_eq_lift_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with z hz
  rw [hz]

def heckeAtkinUnitary {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    Lp ℂ 2 (quotientArea (N * p)) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea (N * p)) :=
  normalizerUnitary (heckeAtkinLehnerData hpN) hp (Nat.mul_comm p N)

lemma heckeAtkinUnitary_involutive {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    Function.Involutive (heckeAtkinUnitary hp hpN) := by
  intro u
  apply surfaceL2Lift_injective_ae
  let w := heckeAtkinLehnerData hpN
  have h1 := surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N) (heckeAtkinUnitary hp hpN u)
  have h2 := (w.measurePreserving hp).quasiMeasurePreserving.ae
    (surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N) u)
  filter_upwards [h1, h2] with z hz1 hz2
  change surfaceL2Lift (heckeAtkinUnitary hp hpN (heckeAtkinUnitary hp hpN u)) z =
    surfaceL2Lift (heckeAtkinUnitary hp hpN u) (w.element hp • z) at hz1
  change surfaceL2Lift (heckeAtkinUnitary hp hpN u) (w.element hp • z) =
    surfaceL2Lift u (w.element hp • (w.element hp • z)) at hz2
  rw [hz1, hz2, ← mul_smul]
  change surfaceL2Lift u (((heckeAtkinLehnerData hpN).element hp *
    (heckeAtkinLehnerData hpN).element hp) • z) = _
  rw [heckeAtkinLehner_square hp hpN, realEmbedding_smul]
  exact surfaceL2Lift_invariant u
    (gammaEffectiveProjection (N * p) ⟨heckeAtkinLehnerSquare hpN, heckeAtkinLehnerSquare_mem hpN⟩) z

lemma heckeAtkinUnitary_isSelfAdjoint {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    IsSelfAdjoint (heckeAtkinUnitary hp hpN).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hv : (heckeAtkinUnitary hp hpN).symm v = heckeAtkinUnitary hp hpN v := by
    apply (heckeAtkinUnitary hp hpN).injective
    rw [LinearIsometryEquiv.apply_symm_apply, heckeAtkinUnitary_involutive hp hpN v]
  exact ((heckeAtkinUnitary hp hpN).inner_map_eq_flip u v).trans
    (congrArg (fun w => inner ℂ u w) hv)

/-- The actual dilation degeneracy is identity degeneracy followed by the genuine partial
Atkin–Lehner involution at the higher level. -/
theorem dilationPullback_eq_heckeAtkinUnitary_levelPullback {N p : ℕ} (hN : 0 < N)
    (hp : 0 < p) (hpN : p.Coprime N) (u : Lp ℂ 2 (quotientArea N)) :
    dilationPullback hN hp u = heckeAtkinUnitary hp hpN
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) := by
  apply surfaceL2Lift_injective_ae
  let w := heckeAtkinLehnerData hpN
  have hD := surfaceL2Lift_dilationPullback_ae hN hp u
  have hU := surfaceL2Lift_normalizerUnitary_ae w hp (Nat.mul_comm p N)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
  have hL := (w.measurePreserving hp).quasiMeasurePreserving.ae
    (surfaceL2Lift_levelPullback_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
  filter_upwards [hD, hU, hL] with z hzD hzU hzL
  change surfaceL2Lift (heckeAtkinUnitary hp hpN
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)) z =
      surfaceL2Lift (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u) (w.element hp • z) at hzU
  rw [hzD, hzU, hzL]
  change surfaceL2Lift u (widthDilation hp • z) =
    surfaceL2Lift u ((heckeAtkinLehnerData hpN).element hp • z)
  rw [heckeAtkinLehner_eq_sigma_dilation hp hpN, mul_smul, realEmbedding_smul]
  exact (surfaceL2Lift_invariant u
    (gammaEffectiveProjection N ⟨heckeSigma hpN, heckeSigma_mem hpN⟩) (widthDilation hp • z)).symm

/-- The genuine original surface Hecke correspondence is self-adjoint at every coprime
positive index. -/
theorem heckeCorrespondence_isSelfAdjoint {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (hpN : p.Coprime N) : IsSelfAdjoint (heckeCorrespondence hN hp) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u)) v =
    inner ℂ u ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp v))
  rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right,
    dilationPullback_eq_heckeAtkinUnitary_levelPullback hN hp hpN,
    dilationPullback_eq_heckeAtkinUnitary_levelPullback hN hp hpN]
  have hs := (heckeAtkinUnitary_isSelfAdjoint hp hpN).isSymmetric
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v)
  change inner ℂ (heckeAtkinUnitary hp hpN (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u))
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v) =
    inner ℂ (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) u)
      (heckeAtkinUnitary hp hpN (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) v)) at hs
  rw [hs]
  simp only [map_inv₀, Complex.conj_ofReal]

end

end Erdos287.SpectralGap.Hecke
