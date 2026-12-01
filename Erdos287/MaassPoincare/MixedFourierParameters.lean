module

public import Erdos287.MaassPoincare.MixedModulusBlock
public import Erdos287.MaassPoincare.NormalizedFourier

/-! The actual mixed Poincare Fourier coefficient indexed by modulus, unit and translate. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer CuspMultiplicity

set_option backward.isDefEq.respectTransparency false

lemma mixedPositiveRow_first_pos {u v : ℕ} (hu : 1 < u) (r : MixedPositiveRow u v) : 0 < r.val.1 := by
  have hn := r.datum.c_ne_zero_of_one_lt_u hu
  have hz : r.val.1 ≠ 0 := hn
  exact lt_of_le_of_ne r.property.2.first_nonneg (Ne.symm hz)

def mixedNondiagonalEquiv {u v : ℕ} (hu : 1 < u) : MixedNondiagonalRow u v ≃ MixedPositiveRow u v where
  toFun := Subtype.val
  invFun r := ⟨r, mixedPositiveRow_first_pos hu r⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mixedParametersCosetEquiv {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v) :
    MixedRowParameters u v ≃ CuspCoset (u * v) :=
  (mixedRowDecompositionEquiv hv).trans ((mixedNondiagonalEquiv hu).trans
    (MixedPositiveRow.equiv w (by omega) hv))

/-- The concrete mixed matrix in the unique `(c,D mod vc,k)` parametrization. -/
def mixedParameterData {u v : ℕ} (p : MixedRowParameters u v) : Data u v :=
  ((mixedRowOfUnit u v p.1.val p.1.property.2 p.2.1).datum).rightShift p.2.2

lemma term_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℤ) (φ : ℝ → ℂ) (p : MixedRowParameters u v) (z : UpperHalfPlane) :
    term n φ (mixedParametersCosetEquiv w hu hv p) (w.element (by omega) • z) =
      seed n φ ((mixedParameterData p).element (by omega) • z) := by
  change term n φ (MixedPositiveRow.coset w (mixedParameterRow p)) (w.element (by omega) • z) = _
  rw [MixedPositiveRow.term_coset]
  apply seed_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

lemma fourierCoefficient_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (φ : ℝ → ℂ) (p : MixedRowParameters u v) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => term n φ (mixedParametersCosetEquiv w hu hv p) (w.element (by omega) • z)) m hy =
      fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy := by
  simp only [fourierCoefficient, term_mixedParameters]

lemma fourierCoefficient_series_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series (u * v) n φ (w.element (by omega) • z)) m hy =
      ∑' p : MixedRowParameters u v,
        fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy := by
  rw [fourierCoefficient_translated_series (Nat.mul_pos (by omega) hv) (w.element (by omega)) n m hφ hb hcut hy]
  rw [← (mixedParametersCosetEquiv w hu hv).tsum_eq]
  congr 1
  funext p
  exact fourierCoefficient_mixedParameters w hu hv n m φ p hy

lemma fourierCoefficient_mixedParameters_hasFiniteSupport {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun p : MixedRowParameters u v =>
      fourierCoefficient (fun z => seed n φ ((mixedParameterData p).element (by omega) • z)) m hy)).Finite := by
  apply Set.Finite.of_injOn (f := mixedParametersCosetEquiv w hu hv)
    (t := Function.support (fun q : CuspCoset (u * v) =>
      fourierCoefficient (fun z => term n φ q (w.element (by omega) • z)) m hy))
  · intro p hp
    rwa [Function.mem_support, fourierCoefficient_mixedParameters]
  · exact (mixedParametersCosetEquiv w hu hv).injective.injOn
  · exact fourierCoefficient_translated_term_hasFiniteSupport (Nat.mul_pos (by omega) hv)
      (w.element (by omega)) n m φ hb hcut hy

end
end Erdos287.MaassPoincare
