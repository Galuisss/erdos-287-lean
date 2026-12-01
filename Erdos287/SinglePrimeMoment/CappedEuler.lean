import Erdos287.SinglePrimeMoment.MarkedEuler

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory BFMCoefficients ZeroMomentMellin EulerFactors

/-- The additional coordinate is active only at primes at most the actual cutoff `y`. -/
def cappedStateWeight {n : ℕ} (N : ℝ) (y : ℕ) (q : Fin n) (p : ℕ) (v : PrimeState n)
    (s t : Fin n → ℝ) : ℂ := by
  classical
  exact if p ≤ y ∨ stateAllowed q v then totientStateWeight N p v s t else 0

def cappedPrimeFactor {n : ℕ} (N : ℝ) (y : ℕ) (q : Fin n) (p : ℕ) (s t : Fin n → ℝ) : ℂ :=
  ∑ v : PrimeState n, cappedStateWeight N y q p v s t

theorem cappedStateWeight_zero {n : ℕ} (N : ℝ) (y : ℕ) (q : Fin n) (p : ℕ) (s t : Fin n → ℝ) :
    cappedStateWeight N y q p 0 s t = 1 := by
  change cappedStateWeight N y q p .absent s t = 1
  simp [cappedStateWeight, stateAllowed, totientStateWeight]

theorem cappedStateWeight_norm_le {n : ℕ} (N : ℝ) (y : ℕ) (q : Fin n) (p : ℕ) (v : PrimeState n)
    (s t : Fin n → ℝ) : ‖cappedStateWeight N y q p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  classical
  unfold cappedStateWeight
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (totientStateWeight N p v s t)

theorem cappedStateWeight_products_norm_le {n W : ℕ} (N : ℝ) (y : ℕ) (q : Fin n)
    (a : PrimeDecoration n W) (s t : Fin n → ℝ) :
    ‖decorationProduct (fun (p : OutsidePrime W) v ↦ cappedStateWeight N y q p v s t) a‖ ≤
      ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ := by
  simp only [decorationProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ cappedStateWeight_norm_le N y q p (a p) s t)

theorem cappedStateWeight_products_summable {n W : ℕ} {N : ℝ} (hN : 1 < N)
    (y : ℕ) (q : Fin n) (s t : Fin n → ℝ) :
    Summable (fun a : PrimeDecoration n W ↦ decorationProduct (fun (p : OutsidePrime W) v ↦ cappedStateWeight N y q p v s t) a) := by
  exact ((totientStateWeight_products_summable (W := W) hN s t).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun a ↦ cappedStateWeight_products_norm_le N y q a s t)).of_norm

theorem cappedPrimeFactors_hasProd {n W : ℕ} {N : ℝ} (hN : 1 < N)
    (y : ℕ) (q : Fin n) (s t : Fin n → ℝ) :
    HasProd (fun p : OutsidePrime W ↦ cappedPrimeFactor N y q p s t)
      (∑' a : PrimeDecoration n W, decorationProduct (fun (p : OutsidePrime W) v ↦ cappedStateWeight N y q p v s t) a) :=
  hasProd_state_sums _ (fun p ↦ cappedStateWeight_zero N y q p s t)
    (cappedStateWeight_products_summable hN y q s t)

theorem cappedPrimeFactor_eq_full {n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ) (y : ℕ)
    (q : Fin n) (s t : Fin n → ℝ) (hpy : p ≤ y) :
    cappedPrimeFactor N y q p s t = primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) := by
  unfold cappedPrimeFactor
  simp only [cappedStateWeight, hpy, true_or, ite_true]
  exact totientStateWeight_sum hp N s t

theorem cappedPrimeFactor_eq_marked {n : ℕ} (N : ℝ) (y : ℕ) (q : Fin n) (p : ℕ)
    (s t : Fin n → ℝ) (hyp : y < p) :
    cappedPrimeFactor N y q p s t = markedPrimeFactor N q p s t := by
  classical
  unfold cappedPrimeFactor markedPrimeFactor
  apply Finset.sum_congr rfl
  intro v _
  have hp : ¬p ≤ y := not_le_of_gt hyp
  cases v <;> simp only [cappedStateWeight, hp, stateAllowed, totientStateWeight, primeStateWeight, false_or]
  all_goals split_ifs <;> simp_all

theorem totientStateWeight_abs_tsum_bound {n W : ℕ} {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (s t : Fin n → ℝ) :
    (∑' a : PrimeDecoration n W, ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖) ≤
      (1 + Real.log N) ^ (12 * n) := by
  have hs := (totientStateWeight_products_summable (W := W) hN s t).norm
  calc
    _ ≤ ∑' a : PrimeDecoration n W, tupleTotientMajorant n (Real.log N)⁻¹ (assemble a) :=
      hs.tsum_le_tsum (fun a ↦ totientStateWeight_products_norm_le hN a s t)
        ((tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective)
    _ ≤ ∑' x, tupleTotientMajorant n (Real.log N)⁻¹ x := tsum_comp_le_tsum_of_inj
      (tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))) (tupleTotientMajorant_nonneg _ _) assemble_injective
    _ = (∑' x, pairTotientMajorant (Real.log N)⁻¹ x) ^ n := tupleTotientMajorant_tsum_eq n (inv_pos.mpr (Real.log_pos hN))
    _ ≤ ((Real.log N + 2) ^ 6) ^ n := pow_le_pow_left₀ (tsum_nonneg (pairTotientMajorant_nonneg _))
      (pairTotientMajorant_tsum_bound (Real.log_pos hN)) n
    _ ≤ _ := by
      have hb : Real.log N + 2 ≤ (1 + Real.log N) ^ 2 := by nlinarith
      exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hb 6) n).trans_eq (by
        rw [← pow_mul, ← pow_mul]; congr 1; omega)

theorem cappedPrimeFactor_eulerProduct_norm_le {n W : ℕ} {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (y : ℕ) (q : Fin n) (s t : Fin n → ℝ) :
    ‖∏' p : OutsidePrime W, cappedPrimeFactor N y q p s t‖ ≤ (1 + Real.log N) ^ (12 * n) := by
  rw [(cappedPrimeFactors_hasProd (W := W) hN y q s t).tprod_eq]
  have hs := (cappedStateWeight_products_summable (W := W) hN y q s t).norm
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun a ↦ cappedStateWeight_products_norm_le N y q a s t)
    (totientStateWeight_products_summable (W := W) hN s t).norm).trans (totientStateWeight_abs_tsum_bound hN hv s t))

end

end Erdos287.SinglePrimeMoment
