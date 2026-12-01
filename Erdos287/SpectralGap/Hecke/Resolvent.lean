module

public import Erdos287.SpectralGap.Hecke.FormAdjoint
public import Erdos287.SpectralGap.Hecke.Correspondence
public import Erdos287.MaassPoincare.CuspTransport.Resolvent

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma surfaceResolvent_normalizerUnitary {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (u : Lp ℂ 2 (quotientArea L)) :
    surfaceResolvent hLp (normalizerUnitary w ha hL u) =
      normalizerUnitary w ha hL (surfaceResolvent hLp u) := by
  subst L
  exact CuspTransport.surfaceResolvent_unitary w ha hb u

theorem surfaceResolvent_levelPullback_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea M)) :
    surfaceResolvent hN ((levelPullback hNM hM).adjoint u) =
      (levelPullback hNM hM).adjoint (surfaceResolvent hM u) := by
  apply ext_inner_left ℂ
  intro v
  calc
    _ = inner ℂ (surfaceResolvent hN v) ((levelPullback hNM hM).adjoint u) :=
      ((surfaceResolvent_isSelfAdjoint hN).isSymmetric v _).symm
    _ = inner ℂ (levelPullback hNM hM (surfaceResolvent hN v)) u :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℂ (surfaceResolvent hM (levelPullback hNM hM v)) u :=
      congrArg (fun w : Lp ℂ 2 (quotientArea M) => inner ℂ w u)
        (surfaceResolvent_levelPullback hN hM hNM v).symm
    _ = inner ℂ (levelPullback hNM hM v) (surfaceResolvent hM u) :=
      (surfaceResolvent_isSelfAdjoint hM).isSymmetric _ _
    _ = _ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The actual dilation degeneracy cover intertwines the original surface resolvents. -/
theorem surfaceResolvent_dilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent (Nat.mul_pos hN hp) (dilationPullback hN hp u) =
      dilationPullback hN hp (surfaceResolvent hN u) := by
  change surfaceResolvent (Nat.mul_pos hN hp) (normalizerUnitary (frickeData (N * p))
      (Nat.mul_pos hN hp) (Nat.mul_one (N * p))
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)
        (normalizerUnitary (frickeData N).inverse hN (Nat.mul_one N) u))) = _
  rw [surfaceResolvent_normalizerUnitary _ _ zero_lt_one _ (Nat.mul_pos hN hp),
    surfaceResolvent_levelPullback hN (Nat.mul_pos hN hp) (dvd_mul_right N p),
    surfaceResolvent_normalizerUnitary _ _ zero_lt_one _ hN]
  rfl

/-- The genuine bounded normalized Hecke correspondence commutes with the actual original
Friedrichs resolvent. -/
theorem surfaceResolvent_heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hN (heckeCorrespondence hN hp u) =
      heckeCorrespondence hN hp (surfaceResolvent hN u) := by
  change surfaceResolvent hN ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u)) = _
  rw [map_smul, surfaceResolvent_levelPullback_adjoint hN (Nat.mul_pos hN hp) (dvd_mul_right N p),
    surfaceResolvent_dilationPullback]
  rfl

theorem surfaceResolvent_commute_heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Commute (surfaceResolvent hN) (heckeCorrespondence hN hp) := by
  apply ContinuousLinearMap.ext
  intro u
  exact surfaceResolvent_heckeCorrespondence hN hp u

end

end Erdos287.SpectralGap.Hecke
