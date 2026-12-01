/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The residue permutation is adapted from TauCeti.Data.ZMod.FinEquiv at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
module

public import Erdos287.TauCetiPort.Hecke.PrimeCosets
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

lemma coe_upperReal_smul {p : ℕ} (hp : 0 < p) (j : ℤ) (z : UpperHalfPlane) :
    ((upperReal hp j • z : UpperHalfPlane) : ℂ) = (z + j) / (p : ℂ) := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < p by exact_mod_cast hp)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [upperReal, integralSL_apply]
  norm_num [upperMatrix]
  push_cast
  field_simp [hs, hp0]

theorem upperReal_comp {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (i j : ℤ) (z : UpperHalfPlane) :
    upperReal hp i • (upperReal hq j • z) =
      upperReal (Nat.mul_pos hp hq) (j + (q : ℤ) * i) • z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  apply UpperHalfPlane.ext
  simp only [coe_upperReal_smul, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hp0, hq0]
  ring

theorem dilation_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : UpperHalfPlane) :
    widthDilation hp • (widthDilation hq • z) = widthDilation hq • (widthDilation hp • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul]
  ring

lemma dilation_upper_translate {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (j k t : ℤ) (he : (p : ℤ) * j = k + (q : ℤ) * t) (z : UpperHalfPlane) :
    widthDilation hp • (upperReal hq j • z) =
      realEmbedding (ModularGroup.T ^ t) • (upperReal hq k • (widthDilation hp • z)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : (p : ℂ) * j = k + (q : ℂ) * t := by exact_mod_cast he
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul, coe_upperReal_smul, realEmbedding_smul,
    ModularGroup.coe_T_zpow_smul_eq]
  field_simp [hq0]
  linear_combination hc

open Fin.CommRing in
lemma finZModEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
  rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]

lemma finZModEquiv_symm_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (((ZMod.finEquiv n).symm z : Fin n) : ℕ) = z.val := by
  rw [← ZMod.val_natCast_of_lt ((ZMod.finEquiv n).symm z).isLt,
    ← finZModEquiv_apply, RingEquiv.apply_symm_apply]

def residueMulEquiv (q : ℕ) {p : ℕ} [NeZero q] (hpq : p.Coprime q) : Fin q ≃ Fin q :=
  (ZMod.finEquiv q).toEquiv.trans <|
    (Units.mulLeft (ZMod.unitOfCoprime p hpq)).trans (ZMod.finEquiv q).toEquiv.symm

lemma residueMulEquiv_val (q : ℕ) {p : ℕ} [NeZero q] (hpq : p.Coprime q) (j : Fin q) :
    (residueMulEquiv q hpq j : ℕ) = p * (j : ℕ) % q := by
  change (((ZMod.finEquiv q).symm ((ZMod.unitOfCoprime p hpq : ZMod q) *
    (ZMod.finEquiv q j)) : Fin q) : ℕ) = _
  rw [finZModEquiv_symm_val, finZModEquiv_apply, ZMod.coe_unitOfCoprime,
    ← Nat.cast_mul, ZMod.val_natCast]

def upperSum {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ j : Fin p, f (upperReal hp (j : ℕ) • z)

def dilationFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  f (widthDilation hp • z)

theorem upperSum_dilationFunction {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    upperSum hq (dilationFunction hp f) = dilationFunction hp (upperSum hq f) := by
  letI : NeZero q := ⟨hq.ne'⟩
  funext z
  change (∑ j : Fin q, f (widthDilation hp • (upperReal hq (j : ℕ) • z))) =
    ∑ j : Fin q, f (upperReal hq (j : ℕ) • (widthDilation hp • z))
  calc
    _ = ∑ j : Fin q, f (upperReal hq (residueMulEquiv q hpq j : ℕ) •
        (widthDilation hp • z)) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (p : ℤ) * (j : ℕ) = (residueMulEquiv q hpq j : ℕ) +
          (q : ℤ) * ((p * (j : ℕ)) / q : ℕ) := by
        rw [residueMulEquiv_val]
        exact_mod_cast (Nat.mod_add_div (p * (j : ℕ)) q).symm
      rw [dilation_upper_translate hp hq (j : ℕ) (residueMulEquiv q hpq j : ℕ)
        ((p * (j : ℕ)) / q : ℕ) he z]
      exact hf _ _
    _ = _ := (residueMulEquiv q hpq).sum_comp (fun j : Fin q =>
      f (upperReal hq (j : ℕ) • (widthDilation hp • z)))

end

end Erdos287.TauCetiPort.Hecke
