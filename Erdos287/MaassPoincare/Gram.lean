module

public import Erdos287.MaassPoincare.GramKernel

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def diagonalGram (φ ψ : ℝ → ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))

/-- The explicit two-variable geometric transform in the actual quotient Gram formula. -/
def modulusGram (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, gramKernel n m φ ψ q (y, t)

def gramHeightTerm (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] (y : ℝ) : ℂ :=
  (1 / y ^ 2 : ℝ) •
    (φ y * conj (kloostermanSum q n m * ∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))

lemma gramHeightTerm_eq (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] (y : ℝ) :
    gramHeightTerm n m φ ψ q y =
      conj (kloostermanSum q n m) * ∫ t : ℝ, gramKernel n m φ ψ q (y, t) := by
  rw [integral_gramKernel_horizontal]
  unfold gramHeightTerm
  rw [map_mul]
  simp only [Complex.real_smul]
  ring

lemma integrableOn_gramHeightTerm (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    IntegrableOn (gramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) := by
  have hi := (integrable_gram_height n m hφ hψ q hb hc hφcut hψcut).const_mul
    (conj (kloostermanSum q n m))
  have he : gramHeightTerm n m φ ψ q = fun y => conj (kloostermanSum q n m) *
      ((1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))) := by
    funext y
    rw [gramHeightTerm_eq, integral_gramKernel_horizontal]
  rw [he]
  exact hi.integrableOn

lemma integral_gramHeightTerm (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) [NeZero q] :
    (∫ y in Ioi (0 : ℝ), gramHeightTerm n m φ ψ q y) =
      conj (kloostermanSum q n m) * modulusGram n m φ ψ q := by
  simp_rw [gramHeightTerm_eq]
  rw [integral_const_mul]
  rfl

lemma integrableOn_diagonalHeight {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Ioi (0 : ℝ)) := by
  have hne : ∀ y ∈ Icc b B, y ^ 2 ≠ 0 := fun y hy => pow_ne_zero 2 (hb.trans_le hy.1).ne'
  have hcont : ContinuousOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Icc b B) := by
    fun_prop (disch := aesop)
  have hi : IntegrableOn (fun y => (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y))) (Icc b B) :=
    hcont.integrableOn_compact isCompact_Icc
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hzero : φ y = 0 := by by_contra h; exact hy.2 (hcut y h)
  simp only [hzero, zero_mul, smul_zero]

lemma height_pairing_geometric_finite {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hψ : Continuous ψ) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient (series N m ψ) n y)) =
      (if n = m then (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) +
        ∑ q ∈ activeModuliFinset N hb hc, gramHeightTerm n m φ ψ q.val y := by
  classical
  by_cases hzero : φ y = 0
  · simp [hzero, gramHeightTerm]
  · have hyb := (hφcut y hzero).1
    rw [heightFourierCoefficient_eq _ _ hy,
      fourierCoefficient_series_geometric_finite hN m n hψ hb hc hψcut hyb]
    simp_rw [geometricFourierKernel_eq_rational]
    by_cases hnm : n = m <;>
      simp only [hnm, ↓reduceIte, map_add, map_sum, map_zero, mul_add, mul_zero, smul_add, smul_zero,
        Finset.mul_sum, Finset.smul_sum, gramHeightTerm]

/-- The actual `L²(Γ₀(N)\ℍ)` Gram formula: exact diagonal plus a uniformly finite sum of complete
Kloosterman sums times explicit geometric double integrals. All termwise integrations are integrable. -/
lemma poincareL2_inner_geometric {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      (if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          conj (kloostermanSum q.val n m) * modulusGram n m φ ψ q.val := by
  classical
  let s := activeModuliFinset N hb hc
  have hdiag := integrableOn_diagonalHeight hφ hψ hb hφcut
  have hdiagIf : IntegrableOn (fun y => if n = m then
      (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) (Ioi (0 : ℝ)) := by
    by_cases hnm : n = m <;> simp only [hnm, ↓reduceIte]
    · exact hdiag
    · exact integrableOn_zero
  have hterms (q : Modulus N) : IntegrableOn (gramHeightTerm n m φ ψ q.val) (Ioi (0 : ℝ)) :=
    integrableOn_gramHeightTerm n m hφ hψ q.val hb hc hφcut (fun y hy => (hψcut y hy).1)
  have hsum : IntegrableOn (fun y => ∑ q ∈ s, gramHeightTerm n m φ ψ q.val y) (Ioi (0 : ℝ)) :=
    integrable_finsetSum s (fun q _ => hterms q)
  rw [poincareL2_inner_eq_height hN n m hφ hψ hb hc hφcut hψcut]
  calc
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (series N m ψ) n y))) =
      ∫ y in Ioi (0 : ℝ), (if n = m then (1 / y ^ 2 : ℝ) • (φ y * conj (ψ y)) else 0) +
        ∑ q ∈ s, gramHeightTerm n m φ ψ q.val y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact height_pairing_geometric_finite hN n m hψ hb hc hφcut
        (fun y hy => (hψcut y hy).1) hy
    _ = (if n = m then diagonalGram φ ψ else 0) +
        ∑ q ∈ s, conj (kloostermanSum q.val n m) * modulusGram n m φ ψ q.val := by
      rw [integral_add hdiagIf hsum, integral_finsetSum s (fun q _ => hterms q)]
      simp_rw [integral_gramHeightTerm]
      congr 1
      by_cases hnm : n = m <;> simp [hnm, diagonalGram]

end

end Erdos287.MaassPoincare
