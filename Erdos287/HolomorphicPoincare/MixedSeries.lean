module

public import Erdos287.HolomorphicPoincare.MixedGeometricRow
public import Erdos287.HolomorphicSieve.CuspTransport

/-! The actual native holomorphic cusp translate is the complete sum of mixed primitive rows. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

theorem real_slash_apply (f : UpperHalfPlane → ℂ) (k : ℤ) (g : SL(2, ℝ)) (z : UpperHalfPlane) :
    (f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ g) z =
      f (g • z) * ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ (-k) := by
  have he : Matrix.SpecialLinearGroup.mapGL ℝ g = (g : GL (Fin 2) ℝ) := by ext i j; rfl
  have ha : (g : GL (Fin 2) ℝ) • z = g • z := by
    change (g : GL (Fin 2) ℝ) • z = Matrix.SpecialLinearGroup.mapGL ℝ g • z
    rw [he]
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, UpperHalfPlane.denom, he, ha,
    -Matrix.SpecialLinearGroup.map_apply_coe]

theorem term_slash_mixed_coset {u v : ℕ} (w : Data u v) (hu : 0 < u) (k n : ℕ)
    (r : MixedPositiveRow u v) :
    term k n (MixedPositiveRow.coset w r) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu =
      realHolomorphicTerm k n (r.datum.element hu) := by
  rw [realHolomorphicTerm_eq_slash]
  change (seed n ∣[((2 * k : ℕ) : ℤ)] (Data.relativeElement w r.datum)) ∣[((2 * k : ℕ) : ℤ)]
    normalizerGL w hu = _
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
  congr 1
  change Matrix.SpecialLinearGroup.mapGL ℝ (Data.relativeElement w r.datum) * normalizerGL w hu = _
  have he := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) (Data.realEmbedding_relativeElement_mul w r.datum hu)
  simpa only [map_mul, mapGL_realEmbedding, normalizerGL] using he

theorem series_slash_eq_tsum_mixedRows {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (k n : ℕ) (z : UpperHalfPlane) :
    (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu) z =
      ∑' r : MixedPositiveRow u v, realHolomorphicTerm k n (r.datum.element hu) z := by
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply]
  unfold series
  rw [← tsum_mul_right]
  rw [← (MixedPositiveRow.equiv w hu hv).tsum_eq]
  apply tsum_congr
  intro r
  have he := congrFun (term_slash_mixed_coset w hu k n r) z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply] at he
  exact he

theorem summable_realHolomorphicTerm_mixedRows {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (z : UpperHalfPlane) :
    Summable (fun r : MixedPositiveRow u v => realHolomorphicTerm k n (r.datum.element hu) z) := by
  have hi := (summable_term (N := u * v) hk n (w.element hu • z)).mul_right
    ((((w.element hu 1 0 : ℝ) : ℂ) * (z : ℂ) + ((w.element hu 1 1 : ℝ) : ℂ)) ^ (-((2 * k : ℕ) : ℤ)))
  have hj := hi.comp_injective (MixedPositiveRow.equiv w hu hv).injective
  apply hj.congr
  intro r
  have he := congrFun (term_slash_mixed_coset w hu k n r) z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply] at he
  exact he

end
end Erdos287.HolomorphicPoincare
