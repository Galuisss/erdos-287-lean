module

public import Erdos287.MaassPoincare.MixedFiniteModuli
public import Erdos287.MaassPoincare.MixedInnerProduct

/-! The actual mixed normalized-cusp Gram formula, with fully integrable real-modulus kernels. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory Set
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

def realModulusGram (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, realGramKernel n m φ ψ q (y, t)

def mixedGramHeightTerm {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) (y : ℝ) : ℂ :=
  (1 / y ^ 2 : ℝ) •
    (φ y * conj (mixedKloostermanSum q m n * ∫ t : ℝ, rationalGeometricKernel m n ψ (mixedRealModulus q) y t))

lemma mixedGramHeightTerm_eq {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) (y : ℝ) :
    mixedGramHeightTerm n m φ ψ q y =
      conj (mixedKloostermanSum q m n) * ∫ t : ℝ, realGramKernel n m φ ψ (mixedRealModulus q) (y, t) := by
  rw [integral_realGramKernel_horizontal]
  unfold mixedGramHeightTerm
  rw [map_mul]
  simp only [Complex.real_smul]
  ring

lemma integrableOn_mixedGramHeightTerm {u v : ℕ} (hu : 0 < u) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (q : MixedModulus u v)
    {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    IntegrableOn (mixedGramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) := by
  have hi := (integrable_realGram_height n m hφ hψ (mixedRealModulus q) (mixedRealModulus_one_le hu q)
    hb hc hφcut hψcut).const_mul (conj (mixedKloostermanSum q m n))
  have he : mixedGramHeightTerm n m φ ψ q = fun y => conj (mixedKloostermanSum q m n) *
      ((1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (mixedRealModulus q) y t))) := by
    funext y
    rw [mixedGramHeightTerm_eq, integral_realGramKernel_horizontal]
  rw [he]
  exact hi.integrableOn

lemma integral_mixedGramHeightTerm {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) :
    (∫ y in Ioi (0 : ℝ), mixedGramHeightTerm n m φ ψ q y) =
      conj (mixedKloostermanSum q m n) * realModulusGram n m φ ψ (mixedRealModulus q) := by
  simp_rw [mixedGramHeightTerm_eq]
  rw [integral_const_mul]
  rfl

lemma height_pairing_mixed_geometric_finite {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ ψ : ℝ → ℂ} (hψ : Continuous ψ) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient
      (fun z => series (u * v) m ψ (w.element (by omega) • z)) n y)) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc, mixedGramHeightTerm n m φ ψ q y := by
  classical
  by_cases hzero : φ y = 0
  · simp only [hzero, zero_mul, smul_zero, mixedGramHeightTerm, Finset.sum_const_zero]
  · rw [heightFourierCoefficient_eq _ _ hy,
      fourierCoefficient_series_mixed_geometric_finite w hu hv m n hψ hb hc hψcut (hφcut y hzero).1]
    simp_rw [geometricFourierKernel_eq_rational]
    simp only [map_sum, Finset.mul_sum, Finset.smul_sum, mixedGramHeightTerm]

/-- Genuine quotient Hilbert Gram formula between infinity and a distinct normalized cusp. -/
theorem poincareL2_inner_mixed_geometric {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w (by omega) (poincareL2 (Nat.mul_pos (by omega) hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos (by omega) hv) n hφ hb hφcut) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) * realModulusGram n m φ ψ (mixedRealModulus q) := by
  classical
  let s := mixedActiveModuliFinset (by omega : 0 < u) hv hb hc
  have hterms (q : MixedModulus u v) : IntegrableOn (mixedGramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) :=
    integrableOn_mixedGramHeightTerm (by omega) n m hφ hψ q hb hc hφcut (fun y hy => (hψcut y hy).1)
  rw [poincareL2_inner_normalized_height w (by omega) hv n m hφ hψ hb hc hφcut hψcut]
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∑ q ∈ s, mixedGramHeightTerm n m φ ψ q y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact height_pairing_mixed_geometric_finite w hu hv n m hψ hb hc hφcut
        (fun y hy => (hψcut y hy).1) hy
    _ = _ := by
      rw [integral_finsetSum s (fun q _ => hterms q)]
      simp_rw [integral_mixedGramHeightTerm]
      rfl

end
end Erdos287.MaassPoincare
