/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.IntegralModel

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap
open scoped MatrixGroups

noncomputable section

lemma hecke_bezout {N p : ℕ} (hpN : p.Coprime N) :
    (p : ℤ) * Nat.gcdA p N + (N : ℤ) * Nat.gcdB p N = 1 := by
  have hh := Nat.gcd_eq_gcd_ab p N
  rw [hpN.gcd_eq_one] at hh
  exact hh.symm

/-- The actual partial Atkin–Lehner datum whose first degeneracy is dilation. -/
def heckeAtkinLehnerData {N p : ℕ} (hpN : p.Coprime N) : CuspNormalizer.Data p N where
  a := Nat.gcdA p N
  b := -Nat.gcdB p N
  c := 1
  d := 1
  bezout := by simpa using hecke_bezout hpN

def heckeSigma {N p : ℕ} (hpN : p.Coprime N) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA p N, -Nat.gcdB p N; (N : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination hecke_bezout hpN⟩

theorem heckeSigma_mem {N p : ℕ} (hpN : p.Coprime N) : heckeSigma hpN ∈ Gamma0 N := by
  apply Gamma0_mem.mpr
  simp [heckeSigma]

theorem heckeAtkinLehner_eq_sigma_dilation {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (heckeAtkinLehnerData hpN).element hp = realEmbedding (heckeSigma hpN) * widthDilation hp := by
  let w := heckeAtkinLehnerData hpN
  have hm : w.integralMatrix * (1 : SL(2, ℤ)).val =
      (heckeSigma hpN).val * diagMatrix p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, heckeAtkinLehnerData, CuspNormalizer.Data.integralMatrix,
        heckeSigma, diagMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  have he := integralSL_intertwine hp w.integralMatrix (diagMatrix p)
    w.det_integralMatrix (det_diagMatrix p) 1 (heckeSigma hpN) hm
  have hw : integralSL hp w.integralMatrix w.det_integralMatrix = w.element hp := rfl
  rw [hw, map_one, mul_one, integralSL_diagMatrix] at he
  exact he

def heckeAtkinLehnerSquare {N p : ℕ} (hpN : p.Coprime N) : SL(2, ℤ) :=
  ⟨!![(p : ℤ) * Nat.gcdA p N ^ 2 - (N : ℤ) * Nat.gcdB p N,
      -Nat.gcdB p N * (Nat.gcdA p N + 1);
      (p : ℤ) * N * (Nat.gcdA p N + 1), (p : ℤ) - (N : ℤ) * Nat.gcdB p N], by
    rw [Matrix.det_fin_two_of]
    have hh := congrArg (fun n : ℤ => n ^ 2) (hecke_bezout hpN)
    linear_combination hh⟩

theorem heckeAtkinLehnerSquare_mem {N p : ℕ} (hpN : p.Coprime N) :
    heckeAtkinLehnerSquare hpN ∈ Gamma0 (N * p) := by
  apply Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨Nat.gcdA p N + 1, ?_⟩
  change (p : ℤ) * N * (Nat.gcdA p N + 1) = ((N * p : ℕ) : ℤ) * (Nat.gcdA p N + 1)
  push_cast
  ring

lemma integralSL_square {p : ℕ} (hp : 0 < p) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = (p : ℤ)) (δ : SL(2, ℤ))
    (he : A * A = (p : ℤ) • (δ : Matrix (Fin 2) (Fin 2) ℤ)) :
    integralSL hp A hA * integralSL hp A hA = realEmbedding δ := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => (C i j : ℝ)) he
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh
  change (((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ)) *
    ((Real.sqrt (p : ℝ))⁻¹ • A.map (Int.castRingHom ℝ))) i j =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul]
  field_simp [hs]
  rw [hs2]
  linear_combination hh

/-- The square is an actual level-`Np` congruence element, so it acts trivially on that surface. -/
theorem heckeAtkinLehner_square {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (heckeAtkinLehnerData hpN).element hp * (heckeAtkinLehnerData hpN).element hp =
      realEmbedding (heckeAtkinLehnerSquare hpN) := by
  let w := heckeAtkinLehnerData hpN
  have hm : w.integralMatrix * w.integralMatrix =
      (p : ℤ) • (heckeAtkinLehnerSquare hpN).val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, heckeAtkinLehnerData, CuspNormalizer.Data.integralMatrix,
        heckeAtkinLehnerSquare, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  exact integralSL_square hp w.integralMatrix w.det_integralMatrix _ hm

end

end Erdos287.TauCetiPort.Hecke
