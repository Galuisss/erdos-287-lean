module

public import Erdos287.MaassPoincare.Series
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Erdos287.MaassPoincare

open CuspMultiplicity

lemma term_ne_zero_height_ge {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (q : CuspCoset N) (z : UpperHalfPlane)
    (hq : term n φ q z ≠ 0) : b ≤ height q z := by
  induction q using Quotient.inductionOn with | h g =>
    change b ≤ height (mkCoset g) z
    rw [height_mk]
    apply hφ
    intro hzero
    apply hq
    change seed n φ (g.val • z) = 0
    simp only [seed, hzero, zero_mul]

/-- The proved primitive-row packing bound is the multiplicity bound for the actual cusp cosets. -/
lemma ncard_height_ge_le {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane)
    {b : ℝ} (hb : 0 < b) :
    ({q : CuspCoset N | b ≤ height q z}.ncard : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
  have hc := Set.ncard_le_ncard_of_injOn (s := {q : CuspCoset N | b ≤ height q z}) row
    (t := primitiveBottomRows z.re z.im b N)
    (fun q hq => ⟨(row_properties q).1, (row_properties q).2.1,
      (row_properties q).2.2, hq⟩) row_injective.injOn
    (finite_primitiveBottomRows z.re z.im_pos hb hN)
  exact le_trans (by exact_mod_cast hc) (ncard_primitiveBottomRows_le z.re z.im_pos hb hN)

/-- The geometric `1 + π/(Nb)` factor controls the actual squared Poincaré sum pointwise. -/
lemma norm_series_sq_le {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    ‖series N n φ z‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∑' q : CuspCoset N, ‖term n φ q z‖ ^ 2 := by
  classical
  let hf := finite_height_ge hN z hb
  let s := hf.toFinset
  have hzero : ∀ q ∉ s, term n φ q z = 0 := by
    intro q hq
    by_contra hne
    exact hq (hf.mem_toFinset.mpr (term_ne_zero_height_ge n φ hφ q z hne))
  have hseries : series N n φ z = ∑ q ∈ s, term n φ q z := tsum_eq_sum hzero
  have hsquares : (∑' q : CuspCoset N, ‖term n φ q z‖ ^ 2) =
      ∑ q ∈ s, ‖term n φ q z‖ ^ 2 := by
    apply tsum_eq_sum
    intro q hq
    rw [hzero q hq, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hcard : (s.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
    simpa only [s, ← Set.ncard_eq_toFinset_card _ hf] using ncard_height_ge_le hN z hb
  rw [hseries, hsquares]
  calc
    ‖∑ q ∈ s, term n φ q z‖ ^ 2 ≤ (∑ q ∈ s, ‖term n φ q z‖) ^ 2 := by
      have hn := norm_sum_le s (fun q => term n φ q z)
      have hnonneg : 0 ≤ ∑ q ∈ s, ‖term n φ q z‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith [norm_nonneg (∑ q ∈ s, term n φ q z)]
    _ ≤ (s.card : ℝ) * ∑ q ∈ s, ‖term n φ q z‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
        (fun q => ‖term n φ q z‖)
    _ ≤ (1 + Real.pi / ((N : ℝ) * b)) * ∑ q ∈ s, ‖term n φ q z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The squared-series estimate in the original height function, with all Fourier phases canceled. -/
lemma norm_series_sq_le_height_sum {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    ‖series N n φ z‖ ^ 2 ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∑' q : CuspCoset N, ‖φ (height q z)‖ ^ 2 := by
  simpa only [norm_term] using norm_series_sq_le hN n φ hb hφ z

end Erdos287.MaassPoincare
