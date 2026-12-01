module

public import Erdos287.SpectralGap.Hecke.SelfAdjoint
public import Erdos287.SpectralGap.Hecke.DilationForm

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma fricke_smul_involutive {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (frickeData N).element hN • ((frickeData N).element hN • z) = z := by
  apply UpperHalfPlane.ext
  rw [coe_fricke_smul, coe_fricke_smul]
  have hNZ : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz : (z : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    exact z.im_pos.ne' hi
  field_simp [hNZ, hz]

theorem frickeUnitary_involutive {N : ℕ} (hN : 0 < N) : Function.Involutive (frickeUnitary hN) := by
  intro u
  apply surfaceL2Lift_injective_ae
  have h1 := surfaceL2Lift_frickeUnitary_ae hN (frickeUnitary hN u)
  have h2 := ((frickeData N).measurePreserving hN).quasiMeasurePreserving.ae
    (surfaceL2Lift_frickeUnitary_ae hN u)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2, fricke_smul_involutive hN]

lemma normalizerUnitary_inverse {a b L : ℕ} (w : CuspNormalizer.Data a b) (ha : 0 < a)
    (hL : a * b = L) (u : Lp ℂ 2 (quotientArea L)) :
    normalizerUnitary w.inverse ha hL u = (normalizerUnitary w ha hL).symm u := by
  subst L
  exact CuspTransport.unitary_inverse_apply w ha u

lemma inverseFrickeUnitary_eq {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    inverseFrickeUnitary hN u = frickeUnitary hN u := by
  have he := normalizerUnitary_inverse (frickeData N) hN (Nat.mul_one N) u
  change inverseFrickeUnitary hN u = (frickeUnitary hN).symm u at he
  apply (frickeUnitary hN).injective
  rw [he, LinearIsometryEquiv.apply_symm_apply, frickeUnitary_involutive hN u]

def frickeOperator {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (frickeUnitary hN).toContinuousLinearEquiv.toContinuousLinearMap

theorem frickeOperator_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (frickeOperator hN) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hv : (frickeUnitary hN).symm v = frickeUnitary hN v := by
    apply (frickeUnitary hN).injective
    rw [LinearIsometryEquiv.apply_symm_apply, frickeUnitary_involutive hN v]
  exact ((frickeUnitary hN).inner_map_eq_flip u v).trans (congrArg (fun w => inner ℂ u w) hv)

def heckeFrickeMiddle {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint.comp
      ((frickeOperator (Nat.mul_pos hN hp)).comp (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)))

lemma heckeFrickeMiddle_isSelfAdjoint {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    IsSelfAdjoint (heckeFrickeMiddle hN hp) := by
  have hS := (frickeOperator_isSelfAdjoint (Nat.mul_pos hN hp)).adjoint_conj
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp))
  have hc : IsSelfAdjoint ((Real.sqrt (p : ℝ) : ℂ)⁻¹) := by
    change (starRingEnd ℂ) ((Real.sqrt (p : ℝ) : ℂ)⁻¹) = _
    simp only [map_inv₀, Complex.conj_ofReal]
  exact hc.smul hS

lemma heckeCorrespondence_eq_middle_fricke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    heckeCorrespondence hN hp = heckeFrickeMiddle hN hp * frickeOperator hN := by
  apply ContinuousLinearMap.ext
  intro u
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
        (frickeUnitary (Nat.mul_pos hN hp)
          (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (inverseFrickeUnitary hN u))) =
    (Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
        (frickeUnitary (Nat.mul_pos hN hp)
          (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (frickeUnitary hN u)))
  rw [inverseFrickeUnitary_eq]

/-- Every actual good-prime surface Hecke operator commutes with the native Fricke involution. -/
theorem heckeCorrespondence_commute_fricke {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (hpN : p.Coprime N) : Commute (heckeCorrespondence hN hp) (frickeOperator hN) := by
  have hSW : Commute (heckeFrickeMiddle hN hp) (frickeOperator hN) :=
    IsSelfAdjoint.commute_of_mul_eq_isSelfAdjoint _ _ _ (heckeFrickeMiddle_isSelfAdjoint hN hp)
      (frickeOperator_isSelfAdjoint hN) (heckeCorrespondence_isSelfAdjoint hN hp hpN)
      (heckeCorrespondence_eq_middle_fricke hN hp).symm
  show heckeCorrespondence hN hp * frickeOperator hN = frickeOperator hN * heckeCorrespondence hN hp
  rw [heckeCorrespondence_eq_middle_fricke hN hp]
  calc
    _ = (frickeOperator hN * heckeFrickeMiddle hN hp) * frickeOperator hN :=
      congrArg (fun A => A * frickeOperator hN) hSW.eq
    _ = _ := mul_assoc _ _ _

end

end Erdos287.SpectralGap.Hecke
