module

public import Erdos287.HolomorphicSieve.CuspTransport

/-! Exact inverse and Petersson adjoint of the native cusp translation. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory UpperHalfPlane CuspNormalizer
open scoped MatrixGroups ModularForm

variable {u v : ℕ} (w : Data u v) (hu : 0 < u)

theorem normalizerGL_inverse : normalizerGL w.inverse hu = (normalizerGL w hu)⁻¹ := by
  rw [normalizerGL, Data.element_inverse, map_inv]
  rfl

theorem cuspTranslate_inverse_left {k : ℕ} (f : Forms (u * v) k) :
    cuspTranslate w.inverse hu (cuspTranslate w hu f) = f := by
  apply DFunLike.ext
  intro z
  simp only [cuspTranslate_coe, ← SlashAction.slash_mul, normalizerGL_inverse,
    mul_inv_cancel, SlashAction.slash_one]

theorem cuspTranslate_inverse_right {k : ℕ} (f : Forms (u * v) k) :
    cuspTranslate w hu (cuspTranslate w.inverse hu f) = f := by
  apply DFunLike.ext
  intro z
  simp only [cuspTranslate_coe, ← SlashAction.slash_mul, normalizerGL_inverse,
    inv_mul_cancel, SlashAction.slash_one]

theorem peterssonVector_inner_cuspTranslate_left {k : ℕ} [NeZero (u * v)] (f g : Forms (u * v) k) :
    inner ℂ (peterssonVector (cuspTranslate w hu f)) (peterssonVector g) =
      inner ℂ (peterssonVector f) (peterssonVector (cuspTranslate w.inverse hu g)) := by
  have he := peterssonVector_inner_cuspTranslate w hu f (cuspTranslate w.inverse hu g)
  rw [cuspTranslate_inverse_right] at he
  exact he

end
end Erdos287.HolomorphicSieve
