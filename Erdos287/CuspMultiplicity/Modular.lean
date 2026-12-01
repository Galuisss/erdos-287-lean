module

public import Erdos287.CuspMultiplicity
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

@[expose] public section

namespace Erdos287.CuspMultiplicity

open scoped MatrixGroups

/-- Integer bottom row of a modular matrix. -/
def modularBottomRow (g : SL(2, ℤ)) : ℤ × ℤ := (g 1 0, g 1 1)

theorem isCoprime_modularBottomRow (g : SL(2, ℤ)) :
    IsCoprime (modularBottomRow g).1 (modularBottomRow g).2 := by
  apply isCoprime_bottomRow_of_det_one (a := g 0 0) (b := g 0 1)
  simpa only [Matrix.det_fin_two, modularBottomRow] using g.property

/-- The concrete row height is the height of the actual modular action. -/
theorem imageHeight_modularBottomRow (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    imageHeight z.re z.im (modularBottomRow g) = (g • z).im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp [imageHeight, modularBottomRow, Complex.normSq_apply, pow_two]

/-- A finite set of modular representatives with distinct positive bottom rows obeys the strip bound. -/
theorem card_modular_representatives_height_ge (s : Finset SL(2, ℤ))
    (z : UpperHalfPlane) {b : ℝ} {l : ℕ} (hb : 0 < b) (hl : 0 < l)
    (hinj : Set.InjOn modularBottomRow s)
    (hrows : ∀ g ∈ s, PositiveRow (modularBottomRow g) ∧ (l : ℤ) ∣ g 1 0)
    (hheight : ∀ g ∈ s, b ≤ (g • z).im) :
    (s.card : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  classical
  have hc := card_primitive_bottomRows_height_ge (s.image modularBottomRow)
    z.re z.im_pos hb hl (by
      intro r hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨isCoprime_modularBottomRow g, (hrows g hg).1, (hrows g hg).2⟩) (by
      intro r hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
      rw [imageHeight_modularBottomRow]
      exact hheight g hg)
  rwa [Finset.card_image_iff.mpr hinj] at hc

end Erdos287.CuspMultiplicity
