/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The right-coset construction follows TauCeti.NumberTheory.HeckeRing.Basic
at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
module

public import Erdos287.TauCetiPort.Hecke.DoubleCoset
public import Erdos287.SpectralGap.Hecke.Cover
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup CuspNormalizer
open SpectralGap MaassPoincare DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

/-- The exact integral stabilizer of the dilation correspondence. -/
theorem dilation_conjugate_mem_iff {N p : ℕ} (hp : 0 < p) (γ : SL(2, ℤ)) :
    widthDilation hp * realEmbedding γ * (widthDilation hp)⁻¹ ∈ realGamma0 N ↔
      γ ∈ Gamma0 (N * p) := by
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  constructor
  · rintro ⟨δ, hδ, he⟩
    have hdiv : (N : ℤ) ∣ δ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
    obtain ⟨k, hk⟩ := hdiv
    have hmul : widthDilation hp * realEmbedding γ = realEmbedding δ * widthDilation hp := by
      rw [he]
      group
    have hc := congrArg (fun A : SL(2, ℝ) => A 1 0) hmul
    change ((!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] :
        Matrix (Fin 2) (Fin 2) ℝ) *
        (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 1 0 =
      ((δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) 1 0 at hc
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at hc
    have hc' : (γ 1 0 : ℝ) = (p : ℝ) * (δ 1 0 : ℝ) := by
      have hh := congrArg (fun t : ℝ => Real.sqrt (p : ℝ) * t) hc
      field_simp [hs] at hh
      simpa only [hs2] using hh
    have hcint : γ 1 0 = (p : ℤ) * δ 1 0 := by exact_mod_cast hc'
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨k, by rw [hcint, hk]; push_cast; ring⟩
  · intro hγ
    have hdiv : ((N * p : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    obtain ⟨k, hk⟩ := hdiv
    have hdet := det_coe γ
    rw [Matrix.det_fin_two] at hdet
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, (p : ℤ) * γ 0 1; (N : ℤ) * k, γ 1 1], by
      rw [Matrix.det_fin_two_of]
      rw [hk] at hdet
      push_cast at hdet
      convert hdet using 1 <;> ring⟩
    have hδ : δ ∈ Gamma0 N := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact ⟨k, rfl⟩
    have hc : (γ 1 0 : ℝ) = (N : ℝ) * (p : ℝ) * k := by exact_mod_cast hk
    have hm : widthDilation hp * realEmbedding γ = realEmbedding δ * widthDilation hp := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
          (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
        ((!![γ 0 0, (p : ℤ) * γ 0 1; (N : ℤ) * k, γ 1 1] :
          Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
            !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
      all_goals try rw [hc]
      all_goals field_simp [hs] <;> simp only [hs2] <;> ring
    apply Subgroup.mem_map.mpr
    refine ⟨δ, hδ, ?_⟩
    calc
      realEmbedding δ = (realEmbedding δ * widthDilation hp) * (widthDilation hp)⁻¹ := by group
      _ = _ := by rw [← hm]

/-- The actual finite fibre of the identity cover `Γ₀(Np)\ℍ → Γ₀(N)\ℍ`. -/
abbrev LevelIndex (N p : ℕ) := Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)

instance levelIndex_finite (N p : ℕ) [NeZero (N * p)] : Finite (LevelIndex N p) :=
  inferInstance

/-- Determinant-one representatives of the actual real double coset. -/
def dilationRep {N p : ℕ} (hp : 0 < p) (q : LevelIndex N p) : SL(2, ℝ) :=
  widthDilation hp * realEmbedding (q.out : SL(2, ℤ))⁻¹

lemma dilationRep_mem {N p : ℕ} (hp : 0 < p) (q : LevelIndex N p) :
    dilationRep hp q ∈ doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) := by
  apply mem_doubleCoset.mpr
  exact ⟨1, (realGamma0 N).one_mem, realEmbedding (q.out : SL(2, ℤ))⁻¹,
    Subgroup.mem_map_of_mem _ ((Gamma0 N).inv_mem q.out.property), by simp [dilationRep]⟩

theorem dilation_doubleCoset_eq_iUnion {N p : ℕ} (hp : 0 < p) :
    doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) =
      ⋃ q : LevelIndex N p,
        MulOpposite.op (dilationRep hp q) • (realGamma0 N : Set SL(2, ℝ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hb
    let q : LevelIndex N p := QuotientGroup.mk (⟨γ, hγ⟩ : Gamma0 N)⁻¹
    have hi : q.out⁻¹ * (⟨γ, hγ⟩ : Gamma0 N)⁻¹ ∈ (Gamma0 (N * p)).subgroupOf (Gamma0 N) :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    have hq : (q.out : SL(2, ℤ))⁻¹ * γ⁻¹ ∈ Gamma0 (N * p) := hi
    have hq' : γ * (q.out : SL(2, ℤ)) ∈ Gamma0 (N * p) := by
      simpa using (Gamma0 (N * p)).inv_mem hq
    have hc := (dilation_conjugate_mem_iff hp (γ * (q.out : SL(2, ℤ)))).mpr hq'
    refine Set.mem_iUnion.mpr ⟨q, (mem_rightCoset_iff _).mpr ?_⟩
    simpa [dilationRep, map_mul, mul_assoc] using (realGamma0 N).mul_mem ha hc
  · intro hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    have hm := (mem_rightCoset_iff _).mp hq
    apply mem_doubleCoset.mpr
    refine ⟨x * (dilationRep hp q)⁻¹, hm,
      realEmbedding (q.out : SL(2, ℤ))⁻¹,
      Subgroup.mem_map_of_mem _ ((Gamma0 N).inv_mem q.out.property), ?_⟩
    simp [dilationRep, mul_assoc]

theorem dilationRep_coset_injective {N p : ℕ} (hp : 0 < p) :
    Function.Injective fun q : LevelIndex N p ↦
      MulOpposite.op (dilationRep hp q) • (realGamma0 N : Set SL(2, ℝ)) := by
  intro q r hqr
  have hm := (rightCoset_eq_iff (realGamma0 N)).mp hqr.symm
  have hc : widthDilation hp * realEmbedding ((q.out : SL(2, ℤ))⁻¹ * r.out) *
      (widthDilation hp)⁻¹ ∈ realGamma0 N := by
    simpa [dilationRep, map_mul, map_inv, mul_assoc] using hm
  have hi := (dilation_conjugate_mem_iff hp _).mp hc
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq]
  exact hi

end

end Erdos287.TauCetiPort.Hecke
