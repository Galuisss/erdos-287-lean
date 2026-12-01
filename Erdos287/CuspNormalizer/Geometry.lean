module

public import Erdos287.CuspNormalizer.Conjugation
public import Erdos287.CuspMultiplicity.Modular
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups
open MeasureTheory

/-- Casting a modular matrix commutes with its actual upper-half-plane action. -/
theorem realEmbedding_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    realEmbedding g • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((((g 0 0 : ℤ) : ℝ) : ℂ) * z + (((g 0 1 : ℤ) : ℝ) : ℂ)) /
    (((((g 1 0 : ℤ) : ℝ) : ℂ)) * z + (((g 1 1 : ℤ) : ℝ) : ℂ))) =
      (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
  push_cast
  rfl

namespace Data

variable {u v : ℕ}

/-- The normalized cusp coordinate height. -/
noncomputable def cuspHeight (w : Data u v) (hu : 0 < u) (z : UpperHalfPlane) : ℝ :=
  ((w.element hu)⁻¹ • z).im

/-- The normalizing matrix acts by a hyperbolic isometry. -/
theorem isometry (w : Data u v) (hu : 0 < u) :
    Isometry (w.element hu • · : UpperHalfPlane → UpperHalfPlane) :=
  isometry_smul _ _

/-- The normalized cusp coordinates preserve the hyperbolic area measure. -/
theorem measurePreserving (w : Data u v) (hu : 0 < u) :
    MeasurePreserving (w.element hu • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving
    (Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) • · : UpperHalfPlane → UpperHalfPlane)
    volume volume
  exact measurePreserving_smul _ _

/-- The action in cusp coordinates is the ordinary modular action. -/
theorem cuspHeight_conjugate_smul (w : Data u v) (hu : 0 < u)
    (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    w.cuspHeight hu ((w.element hu * realEmbedding g * (w.element hu)⁻¹) • z) =
      (g • ((w.element hu)⁻¹ • z)).im := by
  simp only [cuspHeight, mul_smul, inv_smul_smul, realEmbedding_smul]

/-- The existing primitive-bottom-row bound applies to this actual normalized cusp action. -/
theorem card_representatives_cuspHeight_ge (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (s : Finset SL(2, ℤ)) (z : UpperHalfPlane) {b : ℝ} (hb : 0 < b)
    (hinj : Set.InjOn CuspMultiplicity.modularBottomRow s)
    (hrows : ∀ g ∈ s, CuspMultiplicity.PositiveRow (CuspMultiplicity.modularBottomRow g) ∧
      g ∈ CongruenceSubgroup.Gamma0 (u * v))
    (hheight : ∀ g ∈ s,
      b ≤ w.cuspHeight hu ((w.element hu * realEmbedding g * (w.element hu)⁻¹) • z)) :
    (s.card : ℝ) ≤ 1 + Real.pi / (((u * v : ℕ) : ℝ) * b) := by
  apply CuspMultiplicity.card_modular_representatives_height_ge s ((w.element hu)⁻¹ • z)
    hb (Nat.mul_pos hu hv) hinj
  · intro g hg
    refine ⟨(hrows g hg).1, ?_⟩
    simpa only [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      using (hrows g hg).2
  · intro g hg
    simpa only [cuspHeight_conjugate_smul] using hheight g hg

end Data

end Erdos287.CuspNormalizer
