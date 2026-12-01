import Erdos287.Mertens.FiniteProducts
import Mathlib.Data.Nat.Totient

/-! Exact removal of the fixed pre-sieve factors in the two-stage prime product. -/

namespace Erdos287.Mertens

noncomputable section

open Finset Real

def preSievedPrimeProduct (u W : ℕ) : ℝ :=
  ∏ p ∈ ((Ioc 0 u).filter Nat.Prime) \ W.primeFactors, (1 - (1 : ℝ) / p)

theorem totient_ratio_product {W : ℕ} (hW : 0 < W) :
    (Nat.totient W : ℝ) / W = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
  have ht := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  push_cast at ht
  rw [ht]
  simp only [one_div]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hW.ne')

theorem preSievedPrimeProduct_mul_totient {u W : ℕ} (hW : 0 < W)
    (hWu : ∀ p ∈ W.primeFactors, p ≤ u) :
    preSievedPrimeProduct u W * ((Nat.totient W : ℝ) / W) = primeProduct (u : ℝ) := by
  rw [totient_ratio_product hW]
  have hsub : W.primeFactors ⊆ (Ioc 0 u).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hWu p hp⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  simpa only [preSievedPrimeProduct, primeProduct, Nat.floor_natCast] using
    prod_sdiff (f := fun p : ℕ => 1 - (1 : ℝ) / p) hsub

theorem preSieved_twoStageProduct_eq {u z W : ℕ} (hu : 2 ≤ u) (huz : u ≤ z)
    (hW : 0 < W) (hWu : ∀ p ∈ W.primeFactors, p ≤ u) :
    ((Nat.totient W : ℝ) / W) *
        (preSievedPrimeProduct u W * sieveIntervalProduct u z) =
      primeProduct (z : ℝ) * intervalCorrection u z := by
  calc
    _ = (preSievedPrimeProduct u W * ((Nat.totient W : ℝ) / W)) *
        sieveIntervalProduct u z := by ring
    _ = primeProduct (u : ℝ) * sieveIntervalProduct u z := by
      rw [preSievedPrimeProduct_mul_totient hW hWu]
    _ = _ := twoStageProduct_eq hu huz

theorem normalized_preSieved_twoStageProduct_error {u z W : ℕ} (hu : 2 ≤ u)
    (huz : u ≤ z) (hzlog : 20 ≤ log (z : ℝ)) (hW : 0 < W)
    (hWu : ∀ p ∈ W.primeFactors, p ≤ u) :
    |exp eulerMascheroniConstant * log (z : ℝ) * ((Nat.totient W : ℝ) / W) *
        (preSievedPrimeProduct u W * sieveIntervalProduct u z) - 1| ≤
      40 / log (z : ℝ) + 4 / (u : ℝ) := by
  have heq : ((Nat.totient W : ℝ) / W) *
      (preSievedPrimeProduct u W * sieveIntervalProduct u z) =
      primeProduct (u : ℝ) * sieveIntervalProduct u z := by
    rw [preSieved_twoStageProduct_eq hu huz hW hWu, twoStageProduct_eq hu huz]
  rw [mul_assoc (exp eulerMascheroniConstant * log (z : ℝ)), heq]
  exact normalized_twoStageProduct_error hu huz hzlog

end

end Erdos287.Mertens
