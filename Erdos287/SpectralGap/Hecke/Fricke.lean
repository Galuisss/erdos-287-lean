module

public import Erdos287.SpectralGap.Hecke.Cover
public import Erdos287.MaassPoincare.CuspTransport.Lifts

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

def frickeData (N : ℕ) : Data N 1 :=
  { a := 0, b := -1, c := 1, d := 0, bezout := by ring }

lemma coe_fricke_smul {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (((frickeData N).element hN • z : UpperHalfPlane) : ℂ) = -(1 : ℂ) / ((N : ℂ) * z) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  norm_num [Data.element, Data.matrix, Data.integralMatrix, frickeData, Matrix.smul_apply,
    Matrix.map_apply]
  push_cast
  field_simp [hs]

/-- The exact matrix-action factorization behind the two genuine degeneracy pullbacks. -/
theorem fricke_dilation {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (z : UpperHalfPlane) :
    (frickeData N).element hN • (widthDilation hp • z) =
      (frickeData (N * p)).element (Nat.mul_pos hN hp) • z := by
  apply UpperHalfPlane.ext
  rw [coe_fricke_smul, coe_widthDilation_smul, coe_fricke_smul]
  push_cast
  congr 1
  ring

lemma inverse_fricke_fricke_smul {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (z : UpperHalfPlane) :
    (frickeData N).inverse.element hN •
      ((frickeData (N * p)).element (Nat.mul_pos hN hp) • z) = widthDilation hp • z := by
  rw [← fricke_dilation hN hp z, Data.element_inverse, inv_smul_smul]

def normalizerUnitary {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L) :
    Lp ℂ 2 (quotientArea L) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea L) := by
  subst L
  exact CuspTransport.unitary w ha

lemma surfaceL2Lift_normalizerUnitary_ae {a b L : ℕ} (w : Data a b) (ha : 0 < a)
    (hL : a * b = L) (u : Lp ℂ 2 (quotientArea L)) :
    surfaceL2Lift (normalizerUnitary w ha hL u) =ᵐ[volume]
      (fun z => surfaceL2Lift u (w.element ha • z)) := by
  subst L
  exact CuspTransport.surfaceL2Lift_unitary_ae w ha u

def frickeUnitary {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) :=
  normalizerUnitary (frickeData N) hN (Nat.mul_one N)

def inverseFrickeUnitary {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) :=
  normalizerUnitary (frickeData N).inverse hN (Nat.mul_one N)

lemma surfaceL2Lift_frickeUnitary_ae {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (frickeUnitary hN u) =ᵐ[volume]
      (fun z => surfaceL2Lift u ((frickeData N).element hN • z)) := by
  exact surfaceL2Lift_normalizerUnitary_ae (frickeData N) hN (Nat.mul_one N) u

lemma surfaceL2Lift_inverseFrickeUnitary_ae {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (inverseFrickeUnitary hN u) =ᵐ[volume]
      (fun z => surfaceL2Lift u ((frickeData N).inverse.element hN • z)) := by
  exact surfaceL2Lift_normalizerUnitary_ae (frickeData N).inverse hN (Nat.mul_one N) u

end

end Erdos287.SpectralGap.Hecke
