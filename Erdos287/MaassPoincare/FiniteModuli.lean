module

public import Erdos287.MaassPoincare.ExplicitKernel

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory

/-- Exact support-dependent moduli that can contribute to a pairing of seeds above `b` and `c`. -/
def activeModuli (N : ℕ) (b c : ℝ) : Set (Modulus N) :=
  {q | b * c * (q.val : ℝ) ^ 2 ≤ 1}

lemma finite_activeModuli (N : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (activeModuli N b c).Finite := by
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / (b * c))
  apply Set.Finite.of_injOn (f := fun q : Modulus N => q.val) (t := Set.Iio R)
  · intro q hq
    change b * c * (q.val : ℝ) ^ 2 ≤ 1 at hq
    have hq1 : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
    have hsq : (q.val : ℝ) ≤ (q.val : ℝ) ^ 2 := by nlinarith
    have hbound : (q.val : ℝ) ≤ 1 / (b * c) := by
      apply (le_div_iff₀ (mul_pos hb hc)).2
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hb hc).le]
    exact_mod_cast lt_of_le_of_lt hbound hR
  · exact Subtype.val_injective.injOn
  · exact Set.finite_Iio R

noncomputable def activeModuliFinset (N : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : Finset (Modulus N) :=
  (finite_activeModuli N hb hc).toFinset

lemma geometric_kernel_eq_zero_of_inactive {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcut : ∀ y, φ y ≠ 0 → c ≤ y)
    (q : Modulus N) (hq : q ∉ activeModuli N b c) {y : ℝ} (hyb : b ≤ y) (t : ℝ) :
    geometricFourierKernel n m φ (q.val : ℝ) (by exact_mod_cast NeZero.ne q.val)
      (hb.trans_le hyb) t = 0 := by
  have hh : 1 < b * c * (q.val : ℝ) ^ 2 := lt_of_not_ge hq
  have hhigh : 1 < c * (q.val : ℝ) ^ 2 * y := by
    have hmul := mul_le_mul_of_nonneg_left hyb (mul_nonneg hc.le (sq_nonneg (q.val : ℝ)))
    nlinarith
  exact geometricFourierKernel_eq_zero_of_high n m φ hc hcut _ _ _ hhigh t

/-- A single finite modulus set works throughout the entire positive-height support of the first
seed. Thus the Gram calculation only interchanges finite modulus sums with the height integral. -/
lemma fourierCoefficient_series_geometric_finite {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcut : ∀ y, φ y ≠ 0 → c ≤ y) {y : ℝ} (hyb : b ≤ y) :
    fourierCoefficient (series N n φ) m (hb.trans_le hyb) =
      (if m = n then φ y else 0) +
        ∑ q ∈ activeModuliFinset N hb hc,
          kloostermanSum q.val m n * ∫ t : ℝ, geometricFourierKernel n m φ (q.val : ℝ)
            (by exact_mod_cast NeZero.ne q.val) (hb.trans_le hyb) t := by
  rw [fourierCoefficient_series_geometric hN n m hφ hc hcut]
  congr 1
  apply tsum_eq_sum
  intro q hq
  have hi : q ∉ activeModuli N b c := by
    simpa only [activeModuliFinset, Set.Finite.mem_toFinset] using hq
  simp_rw [geometric_kernel_eq_zero_of_inactive n m φ hb hc hcut q hi hyb]
  simp

end Erdos287.MaassPoincare
