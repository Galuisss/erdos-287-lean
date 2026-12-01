import Erdos287.SinglePrimeMoment.HighFrequency

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin EulerFactors

/-- All retained coordinates are active; this is the large-prime model after marking coordinates. -/
def totientStateWeight {n : ℕ} (N : ℝ) (p : ℕ) (v : PrimeState n) (s t : Fin n → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => stateNumerator N p v s t / ((p : ℂ) - 1)

theorem totientStateWeight_assemble_product {n W : ℕ} (N : ℝ) (a : PrimeDecoration n W)
    (s t : Fin n → ℝ) :
    decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a =
      ∏ j, coordinateTotientTerm N ((assemble a).1 j) ((assemble a).2 j) (s j) (t j) := by
  have hstate : ∀ p ∈ a.support, totientStateWeight N p (a p) s t =
      stateNumerator N p (a p) s t / ((p : ℕ) - 1 : ℕ) := by
    intro p hp
    have hne : a p ≠ .absent := Finsupp.mem_support_iff.mp hp
    cases hv : a p <;> simp_all [totientStateWeight, Nat.cast_sub p.property.1.one_le]
  unfold decorationProduct coordinateTotientTerm
  rw [Finset.prod_congr rfl hstate, Finset.prod_div_distrib, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  change _ = divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 t /
    ∏ j, ((Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient : ℂ)
  rw [divisorMellinFactor_assemble_product]
  congr 1
  exact_mod_cast (assemble_totient_product a).symm

theorem totientStateWeight_products_norm_le {n W : ℕ} {N : ℝ} (hN : 1 < N)
    (a : PrimeDecoration n W) (s t : Fin n → ℝ) :
    ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ ≤
      tupleTotientMajorant n (Real.log N)⁻¹ (assemble a) := by
  rw [totientStateWeight_assemble_product, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ coordinateTotientTerm_norm_le hN _ _ _ _)

theorem totientStateWeight_products_summable {n W : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    Summable (fun a : PrimeDecoration n W ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a) := by
  apply Summable.of_norm
  exact ((tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun a ↦ totientStateWeight_products_norm_le hN a s t)

theorem totientStateWeight_coordinate_sum {n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (s t : Fin n → ℝ) (j : Fin n) :
    totientStateWeight N p (.left j) s t + totientStateWeight N p (.right j) s t +
      totientStateWeight N p (.both j) s t =
      -((p : ℂ) ^ (-mellinShift N (s j)) + (p : ℂ) ^ (-mellinShift N (t j)) -
        (p : ℂ) ^ (-(mellinShift N (s j) + mellinShift N (t j)))) / ((p : ℂ) - 1) := by
  have hstate : totientStateWeight N p (.left j) s t + totientStateWeight N p (.right j) s t +
      totientStateWeight N p (.both j) s t =
      (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
    rw [← stateWeight_coordinate_sum hp N s t j]
    unfold totientStateWeight stateWeight
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp
  rw [hstate, coordinatePrimeContribution_eq hp]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

theorem totientStateWeight_sum {n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ) (s t : Fin n → ℝ) :
    (∑ v : PrimeState n, totientStateWeight N p v s t) =
      primeLocalFactor p ((p : ℝ) - 1) (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) := by
  rw [← (primeStateEquiv n).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  change 1 + (_ + (_ + _)) = _
  simp_rw [← Finset.sum_add_distrib]
  have hsum : (∑ j : Fin n, (totientStateWeight N p (.left j) s t +
      (totientStateWeight N p (.right j) s t + totientStateWeight N p (.both j) s t))) =
      ∑ j : Fin n, -((p : ℂ) ^ (-mellinShift N (s j)) + (p : ℂ) ^ (-mellinShift N (t j)) -
        (p : ℂ) ^ (-(mellinShift N (s j) + mellinShift N (t j)))) / ((p : ℂ) - 1) := by
    apply Finset.sum_congr rfl
    intro j _
    simpa only [add_assoc] using totientStateWeight_coordinate_sum hp N s t j
  rw [hsum]
  unfold primeLocalFactor localFactor primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem totientEuler_hasProd {n W : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    HasProd (fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)))
      (∑' a : PrimeDecoration n W, decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a) := by
  have hp := hasProd_state_sums (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t)
    (fun _ ↦ rfl) (totientStateWeight_products_summable hN s t)
  have hfun : (fun p : OutsidePrime W ↦ ∑ v : PrimeState n, totientStateWeight N p v s t) =
      fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) :=
    funext fun p ↦ totientStateWeight_sum p.property.1 N s t
  rwa [hfun] at hp

/-- A global bound for any retained dimension and any excluded-prime set. -/
theorem totientEulerProduct_norm_le {n W : ℕ} {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N) (s t : Fin n → ℝ) :
    ‖∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j))‖ ≤ (1 + Real.log N) ^ (12 * n) := by
  rw [(totientEuler_hasProd (W := W) hN s t).tprod_eq]
  have hs := (totientStateWeight_products_summable (W := W) hN s t).norm
  calc
    _ ≤ ∑' a : PrimeDecoration n W,
        ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' a : PrimeDecoration n W, tupleTotientMajorant n (Real.log N)⁻¹ (assemble a) :=
      hs.tsum_le_tsum (fun a ↦ totientStateWeight_products_norm_le hN a s t)
        ((tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective)
    _ ≤ ∑' x, tupleTotientMajorant n (Real.log N)⁻¹ x := tsum_comp_le_tsum_of_inj
      (tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN)))
      (tupleTotientMajorant_nonneg _ _) assemble_injective
    _ = (∑' x, pairTotientMajorant (Real.log N)⁻¹ x) ^ n := tupleTotientMajorant_tsum_eq n (inv_pos.mpr (Real.log_pos hN))
    _ ≤ ((Real.log N + 2) ^ 6) ^ n := pow_le_pow_left₀ (tsum_nonneg (pairTotientMajorant_nonneg _))
      (pairTotientMajorant_tsum_bound (Real.log_pos hN)) n
    _ ≤ _ := by
      have hb : Real.log N + 2 ≤ (1 + Real.log N) ^ 2 := by nlinarith
      exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hb 6) n).trans_eq (by
        rw [← pow_mul, ← pow_mul]; congr 1; omega)

end

end Erdos287.SinglePrimeMoment
