import Erdos287.EulerFactors
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The convergent correction product over the actual large primes. -/

namespace Erdos287.EulerFactors

noncomputable section

open Filter Topology

abbrev LargePrime (U : ℕ) := {p : ℕ // p.Prime ∧ U < p}

def correctionFactor {k U : ℕ} (b : ℕ → ℝ) (z z' : Fin k → ℂ)
    (p : LargePrime U) : ℂ := primeLocalFactor p (b p) z z' / primeModel p z z'

private lemma largePrime_size {k U : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (p : LargePrime U) : 24 * (k : ℝ) ≤ p.val := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  exact_mod_cast (show 24 * k ≤ p.val by have hp := p.property.2; nlinarith)

theorem correctionFactor_norm_sub_one {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (b : ℕ → ℝ)
    (hb : ∀ p : LargePrime U, (p.val : ℝ) - 1 ≤ b p)
    (hb' : ∀ p : LargePrime U, b p ≤ p.val)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re)
    (p : LargePrime U) :
    ‖correctionFactor b z z' p - 1‖ ≤ 100 * (k : ℝ) ^ 2 / (p.val : ℝ) ^ 2 :=
  prime_local_ratio_remainder hk (largePrime_size hk hU p) (hb p) (hb' p) z z' hz hz'

theorem correctionFactor_multipliable {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (b : ℕ → ℝ)
    (hb : ∀ p : LargePrime U, (p.val : ℝ) - 1 ≤ b p)
    (hb' : ∀ p : LargePrime U, b p ≤ p.val)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    Multipliable (correctionFactor (U := U) b z z') := by
  have hs0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs : Summable (fun p : LargePrime U => 100 * (k : ℝ) ^ 2 / (p.val : ℝ) ^ 2) := by
    simpa only [Function.comp_apply, mul_one_div] using
      (hs0.subtype (fun p => p.Prime ∧ U < p)).mul_left (100 * (k : ℝ) ^ 2)
  have hn : Summable (fun p : LargePrime U => ‖correctionFactor b z z' p - 1‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (correctionFactor_norm_sub_one hk hU b hb hb' z z' hz hz')
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hn

/-- The full normalized Euler product has a uniform error at the fixed pre-sieve cutoff. -/
theorem correctionProduct_error {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (b : ℕ → ℝ)
    (hb : ∀ p : LargePrime U, (p.val : ℝ) - 1 ≤ b p)
    (hb' : ∀ p : LargePrime U, b p ≤ p.val)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖(∏' p : LargePrime U, correctionFactor b z z' p) - 1‖ ≤
      100 * (k : ℝ) ^ 2 / U := by
  have hm := correctionFactor_multipliable hk hU b hb hb' z z' hz hz'
  have ht := (hm.hasProd.sub_const 1).norm
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro S
  have hP : ∀ p ∈ S.image Subtype.val, U < p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property.2
  have hbP : ∀ p ∈ S.image Subtype.val, (p : ℝ) - 1 ≤ b p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact hb q
  have hbP' : ∀ p ∈ S.image Subtype.val, b p ≤ p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact hb' q
  have h := large_factor_product_relative_error hk hU (S.image Subtype.val) hP b hbP hbP' z z' hz hz'
  rw [Finset.prod_image (fun _ _ _ _ heq => Subtype.ext heq),
    Finset.prod_image (fun _ _ _ _ heq => Subtype.ext heq)] at h
  simpa only [correctionFactor, Finset.prod_div_distrib] using h

end

end Erdos287.EulerFactors
