/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.Gamma0

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

/-- An integral positive-determinant matrix in the original real determinant-one group. -/
def integralSL {p : ℕ} (hp : 0 < p) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = (p : ℤ)) : SL(2, ℝ) :=
  ⟨(Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ), by
    have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
    have hd : (A.map (Int.castRingHom ℝ)).det = (p : ℝ) := by
      exact ((Int.castRingHom ℝ).map_det A).symm.trans
        (by change (A.det : ℝ) = (p : ℝ); exact_mod_cast hA)
    rw [Matrix.det_smul, hd]
    norm_num only [Fintype.card_fin]
    rw [inv_pow, hs2]
    exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')⟩

@[simp] lemma integralSL_apply {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (i j : Fin 2) :
    integralSL hp A hA i j = (Real.sqrt (p : ℝ))⁻¹ * (A i j : ℝ) := rfl

lemma integralSL_injective {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (he : integralSL hp A hA = integralSL hp B hB) : A = B := by
  have hs : (Real.sqrt (p : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp))
  ext i j
  have hh := congrArg (fun g : SL(2, ℝ) => g i j) he
  simp only [integralSL_apply] at hh
  exact_mod_cast mul_left_cancel₀ hs hh

/-- Integral matrix factorisations transport directly to the real Hecke representatives. -/
theorem integralSL_intertwine {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (γ δ : SL(2, ℤ)) (he : A * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * B) :
    integralSL hp A hA * realEmbedding γ = realEmbedding δ * integralSL hp B hB := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => (C i j : ℝ)) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hh
  change ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ) *
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        ((Real.sqrt (p : ℝ))⁻¹ • B.map (Int.castRingHom ℝ))) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul]
  linear_combination (Real.sqrt (p : ℝ))⁻¹ * hh

theorem integralSL_matrix_eq {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (γ δ : SL(2, ℤ))
    (he : integralSL hp A hA * realEmbedding γ = realEmbedding δ * integralSL hp B hB) :
    A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * B := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  ext i j
  have hh := congrArg (fun g : SL(2, ℝ) => g i j) he
  change ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ) *
    (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        ((Real.sqrt (p : ℝ))⁻¹ • B.map (Int.castRingHom ℝ))) i j at hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul] at hh
  field_simp [hs] at hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact_mod_cast hh

def diagMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), 0; 0, 1]

def upperMatrix (p : ℕ) (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, j; 0, (p : ℤ)]

@[simp] lemma det_diagMatrix (p : ℕ) : (diagMatrix p).det = (p : ℤ) := by
  simp [diagMatrix, Matrix.det_fin_two_of]

@[simp] lemma det_upperMatrix (p : ℕ) (j : ℤ) : (upperMatrix p j).det = (p : ℤ) := by
  simp [upperMatrix, Matrix.det_fin_two_of]

lemma integralSL_diagMatrix {p : ℕ} (hp : 0 < p) :
    integralSL hp (diagMatrix p) (det_diagMatrix p) = widthDilation hp := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [integralSL_apply, diagMatrix, widthDilation]
  field_simp [hs]
  exact hs2.symm

/-- The upper-triangular prime representative `(1/√p) [1,j;0,p]`. -/
def upperReal {p : ℕ} (hp : 0 < p) (j : ℤ) : SL(2, ℝ) :=
  integralSL hp (upperMatrix p j) (det_upperMatrix p j)

lemma upperReal_zero {p : ℕ} (hp : 0 < p) : upperReal hp 0 = (widthDilation hp)⁻¹ := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply eq_inv_iff_mul_eq_one.mpr
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (((Real.sqrt (p : ℝ))⁻¹ • (upperMatrix p 0).map (Int.castRingHom ℝ)) *
    !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  all_goals field_simp [hs]
  all_goals nlinarith [hs2]

end

end Erdos287.TauCetiPort.Hecke
