import Erdos287.ZeroMomentMellin.ZetaProduct
import Erdos287.EulerFactors.SmallPrimes

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients EulerFactors

def frozenPrimeProduct (U D : ℕ) : ℂ := ∏ p ∈ preSievePrimes U D, (1 - 1 / (p : ℂ))

def preSieveModel {k : ℕ} (U D : ℕ) (z z' : Fin k → ℂ) : ℂ :=
  ∏ p ∈ preSievePrimes U D, primeModel p z z'

set_option backward.isDefEq.respectTransparency false in
theorem preSieveModel_eq_badPrimes {k : ℕ} (U D : ℕ) (z z' : Fin k → ℂ) :
    preSieveModel U D z z' = ∏ p ∈ badPrimes (preSieveModulus U D), primeModel p z z' := by
  unfold preSieveModel badPrimes
  have hfac : (preSieveModulus U D).primeFactors = preSievePrimes U D :=
    Nat.primeFactors_prod (fun _ hp ↦ prime_of_mem_preSievePrimes hp)
  rw [hfac]
  symm
  exact Finset.prod_subtype_of_mem (s := preSievePrimes U D) (p := Nat.Prime)
    (fun p : ℕ ↦ primeModel p z z') (fun _ hp ↦ prime_of_mem_preSievePrimes hp)

theorem frozenPrimeProduct_ne_zero (U D : ℕ) : frozenPrimeProduct U D ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
  apply one_sub_ne_zero
  rw [norm_div, norm_one, Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity : 0 < (p : ℝ))).mpr (by linarith)

theorem preSieveModel_ne_zero {k : ℕ} (U D : ℕ) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) : preSieveModel U D z z' ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp ↦ primeModel_ne_zero
    (by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le) z z' hz hz'

def badPrimeLogError {k : ℕ} (U D : ℕ) (z z' : Fin k → ℂ) : ℂ :=
  ∑ i, ∑ p ∈ preSievePrimes U D,
    (coordinateLog (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i)) (primePower p (z i + z' i)) -
      Complex.log (1 - 1 / (p : ℂ)))

theorem exp_badPrimeLogError {k : ℕ} (U D : ℕ) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    Complex.exp (badPrimeLogError U D z z') = preSieveModel U D z z' / frozenPrimeProduct U D ^ k := by
  have he (p : ℕ) (hp : p ∈ preSievePrimes U D) (i : Fin k) :
      Complex.exp (coordinateLog (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i)) (primePower p (z i + z' i)) -
        Complex.log (1 - 1 / (p : ℂ))) =
      coordinateModel (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i)) (primePower p (z i + z' i)) /
        (1 - 1 / (p : ℂ)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    rw [Complex.exp_sub, exp_coordinateLog (by positivity)
      ((div_le_iff₀ hp0).mpr (by linarith))
      (norm_primePower_le (by linarith) (hz i)) (norm_primePower_le (by linarith) (hz' i))
      (norm_primePower_le (by linarith) (by simpa only [Complex.add_re] using add_nonneg (hz i) (hz' i))),
      Complex.exp_log]
    apply one_sub_ne_zero
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_iff₀ hp0).mpr (by linarith)
  unfold badPrimeLogError
  simp_rw [Complex.exp_sum]
  have hprod : ∀ i, (∏ p ∈ preSievePrimes U D,
      Complex.exp (coordinateLog (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i)) (primePower p (z i + z' i)) -
        Complex.log (1 - 1 / (p : ℂ)))) =
      (∏ p ∈ preSievePrimes U D, coordinateModel (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i))
        (primePower p (z i + z' i))) / frozenPrimeProduct U D := by
    intro i
    unfold frozenPrimeProduct
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun p hp ↦ he p hp i)
  simp_rw [hprod]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Finset.prod_comm

theorem badPrimeLogError_norm_le {k : ℕ} (U D : ℕ) (hU : 6 ≤ Real.log U) (hD : 0 < D)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re)
    {δ : ℝ} (hzδ : ∀ i, ‖z i‖ ≤ δ) (hzδ' : ∀ i, ‖z' i‖ ≤ δ) :
    ‖badPrimeLogError U D z z'‖ ≤ 8 * (k : ℝ) * δ * (2 * Real.log U + Real.log D) := by
  have hL : 0 ≤ 2 * Real.log U + Real.log D := by
    have := Real.log_natCast_nonneg D
    linarith
  calc
    _ ≤ ∑ i, ‖∑ p ∈ preSievePrimes U D,
        (coordinateLog (1 / (p : ℝ)) (primePower p (z i)) (primePower p (z' i)) (primePower p (z i + z' i)) -
          Complex.log (1 - 1 / (p : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, 8 * δ * (2 * Real.log U + Real.log D) := by
      apply Finset.sum_le_sum
      intro i _
      apply (sum_preSieve_coordinate_log_freeze U D hU hD (hz i) (hz' i)).trans
      exact mul_le_mul_of_nonneg_right (by linarith [hzδ i, hzδ' i]) hL
    _ = _ := by simp; ring

theorem frozen_preSieveModel_ratio_error {k : ℕ} (U D : ℕ) (hU : 6 ≤ Real.log U) (hD : 0 < D)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re)
    {δ : ℝ} (hzδ : ∀ i, ‖z i‖ ≤ δ) (hzδ' : ∀ i, ‖z' i‖ ≤ δ)
    (hsmall : 8 * (k : ℝ) * δ * (2 * Real.log U + Real.log D) ≤ 1) :
    ‖frozenPrimeProduct U D ^ k / preSieveModel U D z z' - 1‖ ≤
      16 * (k : ℝ) * δ * (2 * Real.log U + Real.log D) := by
  have hb := badPrimeLogError_norm_le U D hU hD z z' hz hz' hzδ hzδ'
  have he : frozenPrimeProduct U D ^ k / preSieveModel U D z z' =
      Complex.exp (-badPrimeLogError U D z z') := by
    rw [Complex.exp_neg, exp_badPrimeLogError U D z z' hz hz', inv_div]
  rw [he]
  apply (Complex.norm_exp_sub_one_le (by simpa only [norm_neg] using hb.trans hsmall)).trans
  rw [norm_neg]
  nlinarith

end

end Erdos287.ZeroMomentMellin
