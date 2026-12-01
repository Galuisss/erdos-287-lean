/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.CuspFactor

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke.UpperIntegral

open scoped MatrixGroups

noncomputable section

def affineScale {p : ℕ} (U : UpperIntegral p) : ℚ := (U.a : ℚ) / U.d

def affineShift {p : ℕ} (U : UpperIntegral p) : ℚ := (U.b : ℚ) / U.d

theorem affineScale_pos {p : ℕ} (U : UpperIntegral p) : 0 < U.affineScale :=
  div_pos (by exact_mod_cast U.apos) (by exact_mod_cast U.dpos)

theorem affineScale_mul_level {p : ℕ} (U : UpperIntegral p) :
    U.affineScale * (p : ℚ) = (U.a : ℚ) ^ 2 := by
  unfold affineScale
  have hdet : (U.a : ℚ) * (U.d : ℚ) = (p : ℚ) := by exact_mod_cast U.det
  rw [← hdet]
  have hd : (U.d : ℚ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  push_cast
  field_simp [hd] <;> ring

theorem coe_element_smul {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) (z : UpperHalfPlane) :
    ((U.element hp • z : UpperHalfPlane) : ℂ) = ((U.a : ℂ) * z + U.b) / (U.d : ℂ) := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < p by exact_mod_cast hp)
  have hd : (U.d : ℂ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [element, integralSL_apply]
  norm_num [matrix]
  field_simp [hs, hd]

/-- Every resulting cusp change has positive rational scale, with scale times `p` a positive square. -/
theorem coe_element_smul_affine {p : ℕ} (U : UpperIntegral p) (hp : 0 < p) (z : UpperHalfPlane) :
    ((U.element hp • z : UpperHalfPlane) : ℂ) = (U.affineScale : ℂ) * z + (U.affineShift : ℂ) := by
  rw [coe_element_smul]
  have hd : (U.d : ℂ) ≠ 0 := by exact_mod_cast U.dpos.ne'
  simp only [affineScale, affineShift]
  push_cast
  field_simp [hd]

end

end Erdos287.TauCetiPort.Hecke.UpperIntegral
