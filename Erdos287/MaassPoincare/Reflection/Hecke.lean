module

public import Erdos287.MaassPoincare.Reflection.Smooth
public import Erdos287.MaassPoincare.Reflection.Resolvent
public import Erdos287.SpectralGap.Hecke.FrickeSymmetry

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set SpectralGap SpectralGap.Hecke
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma intertwines_reflection_of_lifts {N M : ℕ}
    (T : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea M))
    (g : UpperHalfPlane → UpperHalfPlane) (hg : QuasiMeasurePreserving g volume volume)
    (hT : ∀ u, surfaceL2Lift (T u) =ᵐ[volume] fun z => surfaceL2Lift u (g z))
    (hc : ∀ z, halfPlane (g z) = g (halfPlane z)) (u : Lp ℂ 2 (quotientArea N)) :
    T (unitary N u) = unitary M (T u) := by
  apply surfaceL2Lift_injective_ae
  filter_upwards [hT (unitary N u), hg.ae (surfaceL2Lift_unitary_ae u),
    surfaceL2Lift_unitary_ae (T u), halfPlane_measurePreserving.quasiMeasurePreserving.ae (hT u)]
      with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, hc]

lemma levelPullback_reflection {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    levelPullback hNM hM (unitary N u) = unitary M (levelPullback hNM hM u) :=
  intertwines_reflection_of_lifts _ id (MeasurePreserving.id volume).quasiMeasurePreserving
    (surfaceL2Lift_levelPullback_ae hNM hM) (fun _ => rfl) u

lemma levelPullback_adjoint_reflection {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea M)) :
    (levelPullback hNM hM).adjoint (unitary M u) = unitary N ((levelPullback hNM hM).adjoint u) := by
  apply ext_inner_right ℂ
  intro v
  calc
    _ = inner ℂ (unitary M u) (levelPullback hNM hM v) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ u (unitary M (levelPullback hNM hM v)) := by
      simpa only [unitary_symm] using (unitary M).inner_map_eq_flip u (levelPullback hNM hM v)
    _ = inner ℂ u (levelPullback hNM hM (unitary N v)) := by rw [levelPullback_reflection]
    _ = inner ℂ ((levelPullback hNM hM).adjoint u) (unitary N v) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by
      simpa only [unitary_symm] using ((unitary N).inner_map_eq_flip
        ((levelPullback hNM hM).adjoint u) v).symm

lemma halfPlane_widthDilation {p : ℕ} (hp : 0 < p) (z : UpperHalfPlane) :
    halfPlane (widthDilation hp • z) = widthDilation hp • halfPlane z := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, coe_widthDilation_smul, coe_widthDilation_smul, coe_halfPlane]
  simp

lemma dilationPullback_reflection {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    dilationPullback hN hp (unitary N u) = unitary (N * p) (dilationPullback hN hp u) :=
  intertwines_reflection_of_lifts _ (fun z => widthDilation hp • z)
    (widthDilation_measurePreserving hp).quasiMeasurePreserving
    (surfaceL2Lift_dilationPullback_ae hN hp) (halfPlane_widthDilation hp) u

/-- Reflection commutes with every genuine native Hecke correspondence. -/
lemma heckeCorrespondence_reflection {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    heckeCorrespondence hN hp (unitary N u) = unitary N (heckeCorrespondence hN hp u) := by
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ • (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint
    (dilationPullback hN hp (unitary N u)) =
    unitary N ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u))
  rw [dilationPullback_reflection, levelPullback_adjoint_reflection, map_smul]

lemma heckeCorrespondence_commute_operator {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Commute (heckeCorrespondence hN hp) (operator N) := by
  apply ContinuousLinearMap.ext
  intro u
  exact heckeCorrespondence_reflection hN hp u

lemma halfPlane_fricke {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    halfPlane ((frickeData N).element hN • z) = (frickeData N).element hN • halfPlane z := by
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, coe_fricke_smul, coe_fricke_smul, coe_halfPlane]
  simp [div_eq_mul_inv, mul_comm]

lemma frickeUnitary_reflection {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    frickeUnitary hN (unitary N u) = unitary N (frickeUnitary hN u) :=
  intertwines_reflection_of_lifts (frickeOperator hN) (fun z => (frickeData N).element hN • z)
    ((frickeData N).measurePreserving hN).quasiMeasurePreserving
    (surfaceL2Lift_frickeUnitary_ae hN) (halfPlane_fricke hN) u

/-- The actual linear geometric reflection commutes with the native Fricke symmetry. -/
lemma frickeOperator_commute_operator {N : ℕ} (hN : 0 < N) :
    Commute (frickeOperator hN) (operator N) := by
  apply ContinuousLinearMap.ext
  intro u
  exact frickeUnitary_reflection hN u

end

end Erdos287.MaassPoincare.Reflection
