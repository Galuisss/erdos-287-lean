import Erdos287.SinglePrimeMoment.CappedEuler

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin EulerFactors

local instance markedCappedDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def twoMarkedStateWeight {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ := if stateAllowed j v then primeStateWeight N i p v s t else 0

def twoMarkedPrimeFactor {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) : ℂ :=
  ∑ v : PrimeState k, twoMarkedStateWeight N i j p v s t

theorem primeStateWeight_norm_le_totient {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖primeStateWeight N i p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  cases v <;> simp only [primeStateWeight, totientStateWeight]
  · exact le_rfl
  all_goals split_ifs <;> first | exact le_rfl | simpa only [norm_zero] using norm_nonneg (_ : ℂ)

theorem twoMarkedStateWeight_norm_le_totient {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖twoMarkedStateWeight N i j p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  unfold twoMarkedStateWeight
  split_ifs
  · exact primeStateWeight_norm_le_totient N i p v s t
  · simpa only [norm_zero] using norm_nonneg (totientStateWeight N p v s t)

theorem twoMarkedStateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j r : Fin k) (s t : Fin k → ℝ) :
    twoMarkedStateWeight N i j p (.left r) s t + twoMarkedStateWeight N i j p (.right r) s t +
      twoMarkedStateWeight N i j p (.both r) s t =
      if r = i ∨ r = j then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s r) (t r) := by
  by_cases hrj : r = j
  · simp [twoMarkedStateWeight, stateAllowed, hrj]
  · have hl : twoMarkedStateWeight N i j p (.left r) s t = primeStateWeight N i p (.left r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    have hh : twoMarkedStateWeight N i j p (.right r) s t = primeStateWeight N i p (.right r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    have hb : twoMarkedStateWeight N i j p (.both r) s t = primeStateWeight N i p (.both r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    rw [hl, hh, hb]
    simpa only [hrj, or_false] using primeStateWeight_coordinate_sum hp N i r s t

theorem twoMarkedPrimeFactor_eq_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j : Fin k) (s t : Fin k → ℝ) :
    twoMarkedPrimeFactor N i j p s t = 1 + ∑ r : Fin k,
      if r = i ∨ r = j then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s r) (t r) := by
  unfold twoMarkedPrimeFactor
  rw [← (primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  rw [show twoMarkedStateWeight N i j p .absent s t = 1 by
    simp [twoMarkedStateWeight, stateAllowed, primeStateWeight]]
  simp_rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simpa only [add_assoc] using twoMarkedStateWeight_coordinate_sum hp N i j r s t

theorem twoMarkedPrimeFactor_eq_localFactor {k n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (s t : Fin k → ℝ) :
    twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t =
      primeLocalFactor p ((p : ℝ) - 1)
        (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r)))) := by
  rw [twoMarkedPrimeFactor_eq_sum hp, ← e.sum_comp]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [true_or, or_true, ite_true, zero_add]
  have hneq (r : Fin n) : ¬(e (.inr r) = e (.inl 0) ∨ e (.inr r) = e (.inl 1)) := by
    rintro (h | h) <;> have ht := e.injective h <;> cases ht
  simp_rw [ite_eq_right (hneq _), coordinatePrimeContribution_eq hp]
  unfold primeLocalFactor localFactor primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_neg, neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

/-- The first marked coordinate is prime; the second is sieved by small primes only. -/
def markedCappedStateWeight {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ :=
  if p ≤ y then primeStateWeight N i p v s t else twoMarkedStateWeight N i j p v s t

def markedCappedPrimeFactor {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ)
    (s t : Fin k → ℝ) : ℂ :=
  if p ≤ y then markedPrimeFactor N i p s t else twoMarkedPrimeFactor N i j p s t

theorem markedCappedStateWeight_sum {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) :
    (∑ v : PrimeState k, markedCappedStateWeight N y i j p v s t) = markedCappedPrimeFactor N y i j p s t := by
  by_cases hp : p ≤ y <;> simp only [markedCappedStateWeight, markedCappedPrimeFactor, hp, ite_true, ite_false] <;> rfl

theorem markedCappedStateWeight_zero {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) :
    markedCappedStateWeight N y i j p 0 s t = 1 := by
  change markedCappedStateWeight N y i j p .absent s t = 1
  simp [markedCappedStateWeight, twoMarkedStateWeight, stateAllowed, primeStateWeight]

theorem markedCappedStateWeight_norm_le {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖markedCappedStateWeight N y i j p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  unfold markedCappedStateWeight
  split_ifs
  · exact primeStateWeight_norm_le_totient N i p v s t
  · exact twoMarkedStateWeight_norm_le_totient N i j p v s t

theorem markedCapped_products_norm_le {k W : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k)
    (a : PrimeDecoration k W) (s t : Fin k → ℝ) :
    ‖decorationProduct (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t) a‖ ≤
      ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ := by
  simp only [decorationProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ markedCappedStateWeight_norm_le N y i j p (a p) s t)

theorem markedCapped_products_summable {k W : ℕ} {N : ℝ} (hN : 1 < N)
    (y : ℕ) (i j : Fin k) (s t : Fin k → ℝ) :
    Summable (fun a : PrimeDecoration k W ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t) a) := by
  exact ((totientStateWeight_products_summable (W := W) hN s t).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun a ↦ markedCapped_products_norm_le N y i j a s t)).of_norm

theorem markedCappedPrimeFactors_hasProd {k W : ℕ} {N : ℝ} (hN : 1 < N)
    (y : ℕ) (i j : Fin k) (s t : Fin k → ℝ) :
    HasProd (fun p : OutsidePrime W ↦ markedCappedPrimeFactor N y i j p s t)
      (∑' a : PrimeDecoration k W,
        decorationProduct (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t) a) := by
  have hp := hasProd_state_sums (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t)
    (fun p ↦ markedCappedStateWeight_zero N y i j p s t) (markedCapped_products_summable hN y i j s t)
  have hfun : (fun p : OutsidePrime W ↦ ∑ v : PrimeState k, markedCappedStateWeight N y i j p v s t) =
      fun p : OutsidePrime W ↦ markedCappedPrimeFactor N y i j p s t :=
    funext fun p ↦ markedCappedStateWeight_sum N y i j p s t
  rwa [hfun] at hp

theorem markedCappedPrimeFactor_eulerProduct_norm_le {k W : ℕ} {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N)
    (y : ℕ) (i j : Fin k) (s t : Fin k → ℝ) :
    ‖∏' p : OutsidePrime W, markedCappedPrimeFactor N y i j p s t‖ ≤ (1 + Real.log N) ^ (12 * k) := by
  rw [(markedCappedPrimeFactors_hasProd (W := W) hN y i j s t).tprod_eq]
  have hs := (markedCapped_products_summable (W := W) hN y i j s t).norm
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun a ↦ markedCapped_products_norm_le N y i j a s t)
    (totientStateWeight_products_summable (W := W) hN s t).norm).trans (totientStateWeight_abs_tsum_bound hN hv s t))

end

end Erdos287.SinglePrimeMoment
