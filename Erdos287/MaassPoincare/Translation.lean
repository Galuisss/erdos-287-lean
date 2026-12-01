module

public import Erdos287.MaassPoincare.BottomRows

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

/-- The integral width-one translation belongs to every actual `Γ₀(N)`. -/
def translation (N : ℕ) (k : ℤ) : CongruenceSubgroup.Gamma0 N :=
  ⟨ModularGroup.T ^ k, by simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow]⟩

/-- Actual horizontal period one of the Poincaré series. -/
lemma series_translate (N : ℕ) (n k : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N n φ ((k : ℝ) +ᵥ z) = series N n φ z := by
  have hh := series_invariant n φ (translation N k) z
  change series N n φ ((ModularGroup.T ^ k) • z) = _ at hh
  rwa [UpperHalfPlane.modular_T_zpow_smul] at hh

/-- Translation of the arithmetic bottom-row parameter. -/
def shiftRow {N : ℕ} (r : PrimitiveRow N) (k : ℤ) : PrimitiveRow N :=
  ⟨(r.val.1, r.val.2 + r.val.1 * k), by
    refine ⟨?_, ?_, r.property.2.2⟩
    · obtain ⟨a, b, hab⟩ := r.property.1
      refine ⟨a - b * k, b, ?_⟩
      nlinarith
    · rcases r.property.2.1 with hc | ⟨hc, hd⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hc, by simpa [hc] using hd⟩⟩

/-- Every `d ↦ d + ck` is a bijection of the exact arithmetic cusp index set. -/
def shiftRowEquiv (N : ℕ) (k : ℤ) : PrimitiveRow N ≃ PrimitiveRow N where
  toFun r := shiftRow r k
  invFun r := shiftRow r (-k)
  left_inv r := by apply Subtype.ext; apply Prod.ext <;> simp [shiftRow]
  right_inv r := by apply Subtype.ext; apply Prod.ext <;> simp [shiftRow]

lemma modularBottomRow_mul_translation (g : SL(2, ℤ)) (k : ℤ) :
    modularBottomRow (g * ModularGroup.T ^ k) =
      (g 1 0, g 1 1 + g 1 0 * k) := by
  simp [modularBottomRow, coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,
    add_comm]

/-- The arithmetic `d + ck` shift is the true modular right translation, modulo the left
parabolic ambiguity already removed by the periodic seed. -/
lemma seed_matrixOfRow_shift {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N) (k : ℤ)
    (z : UpperHalfPlane) :
    seed n φ ((matrixOfRow (shiftRow r k)).val • z) =
      seed n φ ((matrixOfRow r).val • ((k : ℝ) +ᵥ z)) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hh := seed_eq_of_cosetRow_eq n φ he z
  rwa [mul_smul, UpperHalfPlane.modular_T_zpow_smul] at hh

end Erdos287.MaassPoincare
