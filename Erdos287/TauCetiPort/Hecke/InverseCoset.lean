/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: Chris Birkbeck, The Tau Ceti contributors

The Bezout matrices follow the adjugate construction in
TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
module

public import Erdos287.TauCetiPort.Hecke.Gamma0
import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer CongruenceSubgroup SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

/-- Actual integral matrices identify the forward and inverse dilation correspondences. -/
theorem dilation_inv_mem_doubleCoset {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (widthDilation hp)⁻¹ ∈ doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hpN
  let σ : SL(2, ℤ) := ⟨!![u, -v; (N : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  let γ : SL(2, ℤ) := ⟨!![u * (p : ℤ), -v; (N : ℤ), 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hσ : σ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    simp [σ]
  have hγ : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    simp [γ]
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hm : widthDilation hp * realEmbedding σ * widthDilation hp = realEmbedding γ := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
      (σ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) *
        !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [σ, γ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.map_apply]
    all_goals field_simp [hs]
    all_goals ring_nf
    all_goals simp [hs2]
    all_goals ring
  apply mem_doubleCoset.mpr
  refine ⟨realEmbedding σ, Subgroup.mem_map_of_mem _ hσ,
    realEmbedding γ⁻¹, Subgroup.mem_map_of_mem _ ((Gamma0 N).inv_mem hγ), ?_⟩
  calc
    (widthDilation hp)⁻¹ =
        (widthDilation hp)⁻¹ * (widthDilation hp * realEmbedding σ * widthDilation hp) *
          realEmbedding γ⁻¹ := by rw [hm, map_inv]; group
    _ = _ := by rw [map_inv]; group

/-- The actual real `Γ₀(N)` double coset is fixed by inversion at coprime determinant. -/
theorem dilation_doubleCoset_inv_eq {N p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    doubleCoset (widthDilation hp)⁻¹ (realGamma0 N) (realGamma0 N) =
      doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) :=
  doubleCoset_eq_of_mem (dilation_inv_mem_doubleCoset hp hpN)

end

end Erdos287.TauCetiPort.Hecke
