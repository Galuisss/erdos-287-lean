module

public import Erdos287.HolomorphicPoincare.NormalizedFourier
public import Erdos287.MaassPoincare.MixedFourierParameters

/-! The true normalized holomorphic Fourier coefficient in mixed modulus, unit and translate coordinates. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm

set_option backward.isDefEq.respectTransparency false

theorem slash_relativeElement_eq_realHolomorphicTerm {u v : ℕ} (w r : Data u v) (hu : 0 < u)
    (k n : ℕ) :
    (seed n ∣[((2 * k : ℕ) : ℤ)] (Data.relativeElement w r)) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu =
      realHolomorphicTerm k n (r.element hu) := by
  rw [realHolomorphicTerm_eq_slash, ModularForm.SL_slash, ← SlashAction.slash_mul]
  congr 1
  change Matrix.SpecialLinearGroup.mapGL ℝ (Data.relativeElement w r) * normalizerGL w hu = _
  have he := congrArg (Matrix.SpecialLinearGroup.mapGL ℝ) (Data.realEmbedding_relativeElement_mul w r hu)
  simpa only [map_mul, mapGL_realEmbedding, normalizerGL] using he

theorem realHolomorphicTerm_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d)) (k n : ℕ) :
    realHolomorphicTerm k n (r.element hu) = realHolomorphicTerm k n (s.element hu) := by
  have hcoset := (relativeElement_cosetRow_iff w r s hu hv).mpr he
  have hh := congrArg (fun f : UpperHalfPlane → ℂ => f ∣[((2 * k : ℕ) : ℤ)] normalizerGL w hu)
    (slash_seed_eq_of_cosetRow_eq k n hcoset)
  simpa only [slash_relativeElement_eq_realHolomorphicTerm] using hh

theorem term_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (k n : ℕ) (p : MixedRowParameters u v) :
    term k n (mixedParametersCosetEquiv w hu hv p) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega) =
      realHolomorphicTerm k n ((mixedParameterData p).element (by omega)) := by
  change term k n (MixedPositiveRow.coset w (mixedParameterRow p)) ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega) = _
  rw [term_slash_mixed_coset]
  apply realHolomorphicTerm_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

theorem fourierCoefficient_series_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series (u * v) k n ∣[((2 * k : ℕ) : ℤ)] normalizerGL w (by omega)) m hy =
      ∑' p : MixedRowParameters u v,
        fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy := by
  rw [normalizerGL, fourierCoefficient_series_slash hk n m (w.element (by omega)) hy]
  rw [← (mixedParametersCosetEquiv w hu hv).tsum_eq]
  apply tsum_congr
  intro p
  rw [← term_slash_mixedParameters w hu hv k n p]
  rfl

theorem summable_fourierCoefficient_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    Summable (fun p : MixedRowParameters u v =>
      fourierCoefficient (realHolomorphicTerm k n ((mixedParameterData p).element (by omega))) m hy) := by
  have hi := (summable_fourierCoefficient_slash_term (N := u * v) hk n m (w.element (by omega)) hy).comp_injective
    (mixedParametersCosetEquiv w hu hv).injective
  apply hi.congr
  intro p
  rw [← term_slash_mixedParameters w hu hv k n p]
  rfl

end
end Erdos287.HolomorphicPoincare
