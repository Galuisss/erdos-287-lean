/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.PrimeFactor
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

/-- Positive integral upper-triangular data; its affine scale and shift are rational. -/
structure UpperIntegral (p : ℕ) where
  a : ℕ
  d : ℕ
  b : ℤ
  apos : 0 < a
  dpos : 0 < d
  det : a * d = p

namespace UpperIntegral

def matrix {p : ℕ} (U : UpperIntegral p) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(U.a : ℤ), U.b; 0, (U.d : ℤ)]

theorem det_matrix {p : ℕ} (U : UpperIntegral p) : U.matrix.det = (p : ℤ) := by
  simp only [matrix, Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact_mod_cast U.det

def element {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) : SL(2, ℝ) :=
  integralSL hp U.matrix U.det_matrix

end UpperIntegral

/-- Primitive-column reduction of the actual integral positive-determinant matrix. -/
theorem integralSL_upper_factor {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      U.a = Int.gcd (A 0 0) (A 1 0) ∧
        integralSL hp A hA = realEmbedding δ * U.element hp := by
  have hcol : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra hh
    push_neg at hh
    have hd := hA
    rw [Matrix.det_fin_two, hh.1, hh.2] at hd
    norm_num at hd
    omega
  have hg : 0 < Int.gcd (A 0 0) (A 1 0) := by
    rcases hcol with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · rw [Int.gcd_comm]
      exact Int.gcd_pos_of_ne_zero_left _ h
  let g := Int.gcd (A 0 0) (A 1 0)
  obtain ⟨a, c, hac, ha, hc⟩ := Int.exists_gcd_one hg
  change A 0 0 = a * (g : ℤ) at ha
  change A 1 0 = c * (g : ℤ) at hc
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hac
  let δ : SL(2, ℤ) := ⟨!![a, -v; c, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let ε : SL(2, ℤ) := ⟨!![u, v; -c, a], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hδε : δ * ε = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (δ.val * ε.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> simp [δ, ε, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals try ring
    all_goals linear_combination huv
  let B : Matrix (Fin 2) (Fin 2) ℤ := ε.val * A
  have hb00 : B 0 0 = (g : ℤ) := by
    change (ε.val * A) 0 0 = (g : ℤ)
    simp [ε, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [ha, hc]
    linear_combination (g : ℤ) * huv
  have hb10 : B 1 0 = 0 := by
    change (ε.val * A) 1 0 = 0
    simp [ε, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [ha, hc]
    ring
  have hdetB : B.det = (p : ℤ) := by
    change (ε.val * A).det = (p : ℤ)
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul]
    exact hA
  have hprod : (g : ℤ) * B 1 1 = (p : ℤ) := by
    rw [Matrix.det_fin_two, hb00, hb10, mul_zero, sub_zero] at hdetB
    exact hdetB
  have hd : 0 < B 1 1 := by
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    nlinarith
  have hdn : ((B 1 1).toNat : ℤ) = B 1 1 := Int.toNat_of_nonneg hd.le
  have hudet : g * (B 1 1).toNat = p := by
    have hh : (g : ℤ) * ((B 1 1).toNat : ℤ) = (p : ℤ) := by
      rw [hdn]
      exact hprod
    exact_mod_cast hh
  let U : UpperIntegral p :=
    { a := g
      d := (B 1 1).toNat
      b := B 0 1
      apos := hg
      dpos := by omega
      det := hudet }
  have hBU : B = U.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpperIntegral.matrix, U, hb00, hb10, hdn]
  have he : A * (1 : SL(2, ℤ)).val = δ.val * U.matrix := by
    rw [← hBU]
    change A * 1 = δ.val * (ε.val * A)
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, hδε]
    simp
  have hn := integralSL_intertwine hp A U.matrix hA U.det_matrix 1 δ he
  rw [map_one, mul_one] at hn
  exact ⟨δ, U, rfl, hn⟩

/-- The factorisation remains concrete after an arbitrary integral modular change of cusp. -/
theorem integralSL_mul_upper_factor {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      integralSL hp A hA * realEmbedding γ = realEmbedding δ * U.element hp := by
  let B := A * γ.val
  have hB : B.det = (p : ℤ) := by
    simp only [B, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one, hA]
  obtain ⟨δ, U, -, he⟩ := integralSL_upper_factor hp B hB
  have hm : A * γ.val = (1 : SL(2, ℤ)).val * B := by simp [B]
  have hn := integralSL_intertwine hp A B hA hB γ 1 hm
  rw [map_one, one_mul, he] at hn
  exact ⟨δ, U, hn⟩

theorem primeReal_mul_upper_factor {p : ℕ} (hp : 0 < p)
    (i : Option (Fin p)) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (U : UpperIntegral p),
      primeReal hp i * realEmbedding γ = realEmbedding δ * U.element hp := by
  cases i with
  | none =>
    simpa only [primeReal, integralSL_diagMatrix] using
      integralSL_mul_upper_factor hp (diagMatrix p) (det_diagMatrix p) γ
  | some j =>
    exact integralSL_mul_upper_factor hp (upperMatrix p (j : ℕ)) (det_upperMatrix p _) γ

end

end Erdos287.TauCetiPort.Hecke
