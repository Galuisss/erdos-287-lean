module

public import Erdos287.CuspNormalizer.Cusp

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

/-- A real horizontal translation as an actual special linear matrix. -/
def translation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The translation lattice of the actual congruence subgroup is exactly `ℤ`. -/
theorem translation_mem_realGamma0_iff (N : ℕ) (t : ℝ) :
    translation t ∈ realGamma0 N ↔ ∃ n : ℤ, t = (n : ℝ) := by
  constructor
  · rintro ⟨g, _, heq⟩
    refine ⟨g 0 1, ?_⟩
    have h := congrArg (fun A : SL(2, ℝ) => A 0 1) heq
    change (g 0 1 : ℝ) = t at h
    exact h.symm
  · rintro ⟨n, rfl⟩
    let g : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    refine ⟨g, ?_, ?_⟩
    · exact CongruenceSubgroup.Gamma0_mem.mpr (by simp [g])
    · apply Subtype.ext
      ext i j
      change (((g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j) = _
      fin_cases i <;> fin_cases j <;> simp [g, translation]

/-- Its upper-half-plane action is ordinary horizontal addition. -/
theorem translation_smul (t : ℝ) (z : UpperHalfPlane) :
    translation t • z = t +ᵥ z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
  simp [translation, add_comm]

namespace Data

variable {u v : ℕ}

/-- Translation by `t` in the normalized cusp coordinates. -/
noncomputable def cuspTranslation (w : Data u v) (hu : 0 < u) (t : ℝ) : SL(2, ℝ) :=
  w.element hu * translation t * (w.element hu)⁻¹

/-- The real cusp translation belongs to the modular group exactly at integral periods. -/
theorem cuspTranslation_mem_realGamma0_iff (w : Data u v) (hu : 0 < u) (t : ℝ) :
    w.cuspTranslation hu t ∈ realGamma0 (u * v) ↔ ∃ n : ℤ, t = (n : ℝ) := by
  exact (Subgroup.mem_normalizer_iff.mp (w.element_mem_normalizer hu) (translation t)).symm.trans
    (translation_mem_realGamma0_iff (u * v) t)

/-- These translations preserve normalized height. -/
theorem cuspHeight_cuspTranslation (w : Data u v) (hu : 0 < u)
    (t : ℝ) (z : UpperHalfPlane) :
    w.cuspHeight hu (w.cuspTranslation hu t • z) = w.cuspHeight hu z := by
  simp only [cuspHeight, cuspTranslation, mul_smul, inv_smul_smul, translation_smul,
    UpperHalfPlane.vadd_im]

end Data

end Erdos287.CuspNormalizer
