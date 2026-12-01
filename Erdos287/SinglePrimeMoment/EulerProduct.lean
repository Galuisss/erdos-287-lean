import Erdos287.SinglePrimeMoment.Fubini

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Filter BFMCoefficients MaynardSieve ZeroMomentMellin

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual local one-prime factor: marked states are absent and the other denominator is `p-1`. -/
def markedPrimeFactor {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ) (s t : Fin k → ℝ) : ℂ :=
  ∑ v : PrimeState k, primeStateWeight N i p v s t

theorem marked_state_products_summable {k W : ℕ} {N : ℝ} (hN : 1 < N) (i : Fin k) (s t : Fin k → ℝ) :
    Summable (fun a : PrimeDecoration k W ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ primeStateWeight N i p v s t) a) := by
  apply Summable.of_norm
  apply (primeStateMajorant_products_summable k W (inv_pos.mpr (Real.log_pos hN))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
  intro a
  rw [decorationProduct, realDecorationProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ primeStateWeight_norm_le p.property.1 hN i (a p) s t)

theorem markedPrimeFactors_hasProd {k W : ℕ} {N : ℝ} (hN : 1 < N) (i : Fin k) (s t : Fin k → ℝ) :
    HasProd (fun p : OutsidePrime W ↦ markedPrimeFactor N i p s t)
      (∑' a : PrimeDecoration k W,
        decorationProduct (fun (p : OutsidePrime W) v ↦ primeStateWeight N i p v s t) a) :=
  hasProd_state_sums _ (fun _ ↦ rfl) (marked_state_products_summable hN i s t)

theorem primeDirichletTerm_tsum_eulerProduct {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeDirichletTerm A U i N x s t) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p s t := by
  have ht : (∑' a : PrimeDecoration k (preSieveModulus U A.modulus), primeDirichletTerm A U i N (assemble a) s t) =
      ∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeDirichletTerm A U i N x s t := by
    apply (assemble_injective (k := k) (W := preSieveModulus U A.modulus)).tsum_eq
      (f := fun x ↦ primeDirichletTerm A U i N x s t)
    intro x hx
    exact primeDirichletTerm_nonzero_range A U i N hx
  rw [← ht]
  simp_rw [primeDirichletTerm_assemble_product]
  rw [tsum_mul_left]
  congr 1
  exact (markedPrimeFactors_hasProd hN i s t).tprod_eq.symm

/-- The full signed finite BFM main term is the genuine marked Euler-product integral. -/
theorem singlePrimeMain_eq_eulerProduct_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (singlePrimeMain A U (coefficients k h δ N hh hN) i : ℂ) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2 := by
  rw [singlePrimeMain_eq_integral_tsum A U i hh hN]
  simp_rw [primeDirichletTerm_tsum_eulerProduct A U i hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  ring

theorem primeStateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j : Fin k) (s t : Fin k → ℝ) :
    primeStateWeight N i p (.left j) s t + primeStateWeight N i p (.right j) s t +
      primeStateWeight N i p (.both j) s t =
      if j = i then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
  by_cases hji : j = i
  · simp [primeStateWeight, stateAllowed, hji]
  · rw [ite_eq_right hji, ← stateWeight_coordinate_sum hp N s t j]
    simp [primeStateWeight, stateAllowed, hji, stateWeight]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp

theorem markedPrimeFactor_eq_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i : Fin k) (s t : Fin k → ℝ) :
    markedPrimeFactor N i p s t = 1 + ∑ j : Fin k,
      if j = i then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
  unfold markedPrimeFactor
  rw [← (primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  change 1 + (_ + (_ + _)) = _
  simp_rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [add_assoc] using primeStateWeight_coordinate_sum hp N i j s t

/-- Reindexing deletes exactly the prime-marked coordinate from the Euler local model. -/
theorem markedPrimeFactor_eq_localFactor {k n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (e : (Fin 1 ⊕ Fin n) ≃ Fin k) (s t : Fin k → ℝ) :
    markedPrimeFactor N (e (.inl 0)) p s t =
      EulerFactors.primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s (e (.inr j)))) (fun j ↦ mellinShift N (t (e (.inr j)))) := by
  rw [markedPrimeFactor_eq_sum hp, ← e.sum_comp]
  simp only [Fintype.sum_sum_type]
  have heq : (∑ j : Fin 1, if e (.inl j) = e (.inl 0) then (0 : ℂ) else
      (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s (e (.inl j))) (t (e (.inl j)))) = 0 := by
    simp [Fin.eq_zero]
  rw [heq, zero_add]
  have hneq (j : Fin n) : e (.inr j) ≠ e (.inl 0) := by
    intro h
    have ht := e.injective h
    cases ht
  simp_rw [ite_eq_right (hneq _), coordinatePrimeContribution_eq hp]
  unfold EulerFactors.primeLocalFactor EulerFactors.localFactor EulerFactors.primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_neg, neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

end

end Erdos287.SinglePrimeMoment
