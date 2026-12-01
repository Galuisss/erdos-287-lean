module

public import Erdos287.MaassPoincare.Series

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

/-- The exact arithmetic index set of the cusp-infinity Poincaré series. -/
def PrimitiveRow (N : ℕ) :=
  {r : ℤ × ℤ // IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (N : ℤ) ∣ r.1}

lemma exists_matrix_of_primitive_row {N : ℕ} (r : PrimitiveRow N) :
    ∃ g : CongruenceSubgroup.Gamma0 N, modularBottomRow g.val = r.val := by
  obtain ⟨a, b, hab⟩ := r.property.1
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![b, -a; r.val.1, r.val.2]
  have hdet : A.det = 1 := by
    simp only [A, Matrix.det_fin_two_of]
    nlinarith
  let g : SL(2, ℤ) := ⟨A, hdet⟩
  have hlevel : g ∈ CongruenceSubgroup.Gamma0 N := by
    change (r.val.1 : ZMod N) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 r.property.2.2
  exact ⟨⟨g, hlevel⟩, rfl⟩

/-- A genuine determinant-one level-`N` matrix with the prescribed arithmetic bottom row. -/
def matrixOfRow {N : ℕ} (r : PrimitiveRow N) : CongruenceSubgroup.Gamma0 N :=
  (exists_matrix_of_primitive_row r).choose

@[simp] lemma matrixOfRow_bottomRow {N : ℕ} (r : PrimitiveRow N) :
    modularBottomRow (matrixOfRow r).val = r.val :=
  (exists_matrix_of_primitive_row r).choose_spec

lemma matrixOfRow_cosetRow {N : ℕ} (r : PrimitiveRow N) :
    cosetRow (matrixOfRow r).val = r.val := by
  unfold cosetRow
  rw [matrixOfRow_bottomRow]
  simp only [positiveRepresentative, r.property.2.1, ↓reduceIte]

/-- The genuine cusp cosets are in bijection with all positive primitive rows of level `N`. -/
def primitiveRowEquiv (N : ℕ) : CuspCoset N ≃ PrimitiveRow N where
  toFun q := ⟨row q, row_properties q⟩
  invFun r := mkCoset (matrixOfRow r)
  left_inv q := by
    apply row_injective
    exact matrixOfRow_cosetRow _
  right_inv r := by
    apply Subtype.ext
    exact matrixOfRow_cosetRow r

/-- Arithmetic bottom-row expansion of the actual automorphic series. -/
lemma series_eq_tsum_bottomRows (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N n φ z =
      ∑' r : PrimitiveRow N, seed n φ ((matrixOfRow r).val • z) := by
  exact ((primitiveRowEquiv N).symm.tsum_eq (fun q => term n φ q z)).symm

end

end Erdos287.MaassPoincare
