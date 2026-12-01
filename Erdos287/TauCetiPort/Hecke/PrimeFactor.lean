/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
and Gamma0.UpperTriFactorization at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
module

public import Erdos287.TauCetiPort.Hecke.IntegralModel
public import Erdos287.TauCetiPort.Hecke.InverseCoset
import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

/-- The usual `p+1` determinant-one representatives for a good prime. -/
def primeReal {p : ℕ} (hp : 0 < p) : Option (Fin p) → SL(2, ℝ)
  | none => widthDilation hp
  | some j => upperReal hp (j : ℕ)

theorem exists_primeReal_factor {N p : ℕ} (hp : p.Prime) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 N) :
    ∃ (i : Option (Fin p)) (δ : SL(2, ℤ)), δ ∈ Gamma0 N ∧
      (widthDilation hp.pos)⁻¹ * realEmbedding γ = realEmbedding δ * primeReal hp.pos i := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  by_cases hpa : (p : ℤ) ∣ γ 0 0
  · obtain ⟨a, ha⟩ := hpa
    let δ : SL(2, ℤ) := ⟨!![a, γ 0 1; γ 1 0, (p : ℤ) * γ 1 1], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet - γ 1 1 * ha⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      exact Gamma0_mem.mp hγ
    have hm : upperMatrix p 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * diagMatrix p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperMatrix, diagMatrix, δ, Matrix.mul_apply, Fin.sum_univ_two, ha, mul_comm]
    have he := integralSL_intertwine hp.pos (upperMatrix p 0) (diagMatrix p)
      (det_upperMatrix p 0) (det_diagMatrix p) γ δ hm
    change upperReal hp.pos 0 * realEmbedding γ = realEmbedding δ *
      integralSL hp.pos (diagMatrix p) (det_diagMatrix p) at he
    rw [upperReal_zero, integralSL_diagMatrix] at he
    exact ⟨none, δ, hδ, he⟩
  · have ha : ((γ 0 0 : ℤ) : ZMod p) ≠ 0 := by
      exact fun h => hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    let x : ZMod p := ((γ 0 0 : ℤ) : ZMod p)⁻¹ * ((γ 0 1 : ℤ) : ZMod p)
    let j : Fin p := ⟨x.val, ZMod.val_lt x⟩
    have hj : ((j : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have hdvd : (p : ℤ) ∣ γ 0 1 - γ 0 0 * (j : ℕ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hj]
      dsimp [x]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, k; (p : ℤ) * γ 1 0, γ 1 1 - γ 1 0 * (j : ℕ)], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + γ 1 0 * hk⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      change (((p : ℤ) * γ 1 0 : ℤ) : ZMod N) = 0
      push_cast
      rw [Gamma0_mem.mp hγ, mul_zero]
    have hm : upperMatrix p 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * upperMatrix p (j : ℕ) := by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [upperMatrix, δ, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hk
      · ring
    have he := integralSL_intertwine hp.pos (upperMatrix p 0) (upperMatrix p (j : ℕ))
      (det_upperMatrix p 0) (det_upperMatrix p (j : ℕ)) γ δ hm
    change upperReal hp.pos 0 * realEmbedding γ = realEmbedding δ * upperReal hp.pos (j : ℕ) at he
    rw [upperReal_zero] at he
    exact ⟨some j, δ, hδ, he⟩

lemma upperReal_eq_invD_mul_T {p : ℕ} (hp : 0 < p) (j : ℤ) :
    upperReal hp j = (widthDilation hp)⁻¹ * realEmbedding (ModularGroup.T ^ j) := by
  have hm : upperMatrix p 0 * (ModularGroup.T ^ j : SL(2, ℤ)).val =
      (1 : SL(2, ℤ)).val * upperMatrix p j := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [upperMatrix, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  have he := integralSL_intertwine hp (upperMatrix p 0) (upperMatrix p j)
    (det_upperMatrix p 0) (det_upperMatrix p j) (ModularGroup.T ^ j) 1 hm
  change upperReal hp 0 * realEmbedding (ModularGroup.T ^ j) = realEmbedding 1 * upperReal hp j at he
  rw [upperReal_zero, map_one, one_mul] at he
  exact he.symm

theorem primeReal_mem_doubleCoset {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N)
    (i : Option (Fin p)) :
    primeReal hp.pos i ∈ doubleCoset (widthDilation hp.pos) (realGamma0 N) (realGamma0 N) := by
  cases i with
  | none => exact mem_doubleCoset_self _ _ _
  | some j =>
    rw [← dilation_doubleCoset_inv_eq hp.pos hpN]
    apply mem_doubleCoset.mpr
    refine ⟨1, (realGamma0 N).one_mem, realEmbedding (ModularGroup.T ^ (j : ℤ)), ?_, ?_⟩
    · apply Subgroup.mem_map_of_mem
      apply Gamma0_mem.mpr
      change ((((ModularGroup.T ^ (j : ℤ) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
    · simpa only [primeReal, one_mul] using upperReal_eq_invD_mul_T hp.pos (j : ℤ)

theorem prime_doubleCoset_eq_iUnion {N p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    doubleCoset (widthDilation hp.pos) (realGamma0 N) (realGamma0 N) =
      ⋃ i : Option (Fin p), MulOpposite.op (primeReal hp.pos i) •
        (realGamma0 N : Set SL(2, ℝ)) := by
  ext x
  constructor
  · intro hx
    rw [← dilation_doubleCoset_inv_eq hp.pos hpN] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hb
    obtain ⟨i, δ, hδ, he⟩ := exists_primeReal_factor hp γ hγ
    refine Set.mem_iUnion.mpr ⟨i, (mem_rightCoset_iff _).mpr ?_⟩
    have heq : a * (widthDilation hp.pos)⁻¹ * realEmbedding γ * (primeReal hp.pos i)⁻¹ =
        a * realEmbedding δ := by rw [mul_assoc a, he]; group
    rw [heq]
    exact (realGamma0 N).mul_mem ha (Subgroup.mem_map_of_mem _ hδ)
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hm := (mem_rightCoset_iff _).mp hi
    obtain ⟨a, ha, b, hb, he⟩ := mem_doubleCoset.mp (primeReal_mem_doubleCoset hp hpN i)
    apply mem_doubleCoset.mpr
    refine ⟨x * (primeReal hp.pos i)⁻¹ * a, (realGamma0 N).mul_mem hm ha, b, hb, ?_⟩
    rw [mul_assoc _ a, mul_assoc _ (a * widthDilation hp.pos), ← he]
    group

end

end Erdos287.TauCetiPort.Hecke
