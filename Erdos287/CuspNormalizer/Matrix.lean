module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

/-- Integral Atkin–Lehner data at the exact divisor `u` of `u * v`. -/
structure Data (u v : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  bezout : (u : ℤ) * a * d - (v : ℤ) * b * c = 1

namespace Data

variable {u v : ℕ}

/-- The unscaled integral matrix has determinant `u`. -/
def integralMatrix (w : Data u v) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.a, w.b; (u : ℤ) * v * w.c, (u : ℤ) * w.d]

theorem det_integralMatrix (w : Data u v) : w.integralMatrix.det = u := by
  simp only [integralMatrix, Matrix.det_fin_two_of]
  linear_combination (u : ℤ) * w.bezout

/-- The width-one real normalization of the Atkin–Lehner matrix. -/
noncomputable def matrix (w : Data u v) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (u : ℝ))⁻¹ • w.integralMatrix.map (Int.castRingHom ℝ)

theorem det_matrix (w : Data u v) (hu : 0 < u) : w.matrix.det = 1 := by
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hd : (w.integralMatrix.map (Int.castRingHom ℝ)).det = (u : ℝ) := by
    change (w.integralMatrix.map fun x : ℤ => (x : ℝ)).det = (u : ℝ)
    rw [← Int.cast_det, w.det_integralMatrix]
    norm_cast
  rw [matrix, Matrix.det_smul, Fintype.card_fin, hd]
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg u)]
  exact inv_mul_cancel₀ huR

/-- The actual element of `SL(2, ℝ)`, with no spectral assumptions. -/
noncomputable def element (w : Data u v) (hu : 0 < u) : SL(2, ℝ) :=
  ⟨w.matrix, w.det_matrix hu⟩

/-- The adjugate corresponds to another integral Atkin–Lehner datum. -/
def inverse (w : Data u v) : Data u v where
  a := w.d
  b := -w.b
  c := -w.c
  d := w.a
  bezout := by simpa [mul_comm, mul_left_comm, mul_assoc] using w.bezout

@[simp]
theorem element_inverse (w : Data u v) (hu : 0 < u) :
    w.inverse.element hu = (w.element hu)⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [element, matrix, integralMatrix, inverse]

end Data

/-- The prescribed cusp matrix for arbitrary integer Bézout coefficients. -/
def cuspDataOfBezout (u v : ℕ) (b d : ℤ)
    (hbezout : (u : ℤ) * d - (v : ℤ) * b = 1) : Data u v where
  a := 1
  b := b
  c := 1
  d := d
  bezout := by simpa using hbezout

theorem matrix_cuspDataOfBezout (u v : ℕ) (b d : ℤ)
    (hbezout : (u : ℤ) * d - (v : ℤ) * b = 1) :
    (cuspDataOfBezout u v b d hbezout).matrix =
      (Real.sqrt (u : ℝ))⁻¹ •
        !![(u : ℝ), (b : ℝ); (u : ℝ) * v, (u : ℝ) * d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.matrix, Data.integralMatrix, cuspDataOfBezout]

/-- Canonical Bézout coefficients for the cusp `1 / v`. -/
def cuspData (u v : ℕ) (hcoprime : u.Coprime v) : Data u v where
  a := 1
  b := -Nat.gcdB u v
  c := 1
  d := Nat.gcdA u v
  bezout := by
    have h := Nat.gcd_eq_gcd_ab u v
    rw [hcoprime.gcd_eq_one] at h
    simpa using h.symm

end Erdos287.CuspNormalizer
