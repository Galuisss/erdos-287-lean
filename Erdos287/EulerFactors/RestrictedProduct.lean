import Erdos287.EulerFactors.Infinite
import Erdos287.PreSieve

/-! Euler corrections on the precise set of primes excluded by the pre-sieve. -/

namespace Erdos287.EulerFactors

noncomputable section

open Filter Topology

def localCorrection {k : ℕ} (p b : ℝ) (z z' : Fin k → ℂ) : ℂ :=
  primeLocalFactor p b z z' / primeModel p z z'

private lemma size_of_cutoff {k U n : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (hn : U < n) : 24 * (k : ℝ) ≤ n := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  exact_mod_cast (show 24 * k ≤ n by nlinarith)

theorem correction_multipliable_of_injective {ι : Type*} {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (p : ι → ℕ) (hp : Function.Injective p)
    (hlarge : ∀ i, U < p i) (b : ℕ → ℝ)
    (hb : ∀ i, (p i : ℝ) - 1 ≤ b (p i)) (hb' : ∀ i, b (p i) ≤ p i)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    Multipliable (fun i => localCorrection (p i) (b (p i)) z z') := by
  have hs0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs : Summable (fun i => 100 * (k : ℝ) ^ 2 / (p i : ℝ) ^ 2) := by
    simpa only [mul_one_div, Function.comp_apply] using
      (hs0.comp_injective hp).mul_left (100 * (k : ℝ) ^ 2)
  have hn : Summable (fun i => ‖localCorrection (p i) (b (p i)) z z' - 1‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => prime_local_ratio_remainder hk
      (size_of_cutoff hk hU (hlarge i)) (hb i) (hb' i) z z' hz hz')
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hn

theorem correctionProduct_error_of_injective {ι : Type*} {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (p : ι → ℕ) (hp : Function.Injective p)
    (hlarge : ∀ i, U < p i) (b : ℕ → ℝ)
    (hb : ∀ i, (p i : ℝ) - 1 ≤ b (p i)) (hb' : ∀ i, b (p i) ≤ p i)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖(∏' i, localCorrection (p i) (b (p i)) z z') - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  have hm := correction_multipliable_of_injective hk hU p hp hlarge b hb hb' z z' hz hz'
  apply le_of_tendsto (hm.hasProd.sub_const 1).norm
  apply Eventually.of_forall
  intro S
  have hP : ∀ n ∈ S.image p, U < n := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact hlarge i
  have hbP : ∀ n ∈ S.image p, (n : ℝ) - 1 ≤ b n := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact hb i
  have hbP' : ∀ n ∈ S.image p, b n ≤ n := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact hb' i
  have h := large_factor_product_relative_error hk hU (S.image p) hP b hbP hbP' z z' hz hz'
  rw [Finset.prod_image (fun _ _ _ _ heq => hp heq),
    Finset.prod_image (fun _ _ _ _ heq => hp heq)] at h
  simpa only [localCorrection, Finset.prod_div_distrib] using h

abbrev PreSieveOutsidePrime (U D : ℕ) :=
  {p : ℕ // p.Prime ∧ ¬p ∣ preSieveModulus U D}

theorem preSieveOutsidePrime_large {U D : ℕ} (p : PreSieveOutsidePrime U D) : U < p.val := by
  by_contra! h
  exact p.property.2 (dvd_preSieveModulus_of_small_prime p.property.1 h)

/-- The actual omitted-prime correction product, with every bad template prime removed. -/
theorem preSieve_correctionProduct_error {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (D : ℕ) (b : ℕ → ℝ)
    (hb : ∀ p : PreSieveOutsidePrime U D, (p.val : ℝ) - 1 ≤ b p)
    (hb' : ∀ p : PreSieveOutsidePrime U D, b p ≤ p.val)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖(∏' p : PreSieveOutsidePrime U D, localCorrection p (b p) z z') - 1‖ ≤
      100 * (k : ℝ) ^ 2 / U :=
  correctionProduct_error_of_injective hk hU Subtype.val Subtype.val_injective
    preSieveOutsidePrime_large b hb hb' z z' hz hz'

end

end Erdos287.EulerFactors
