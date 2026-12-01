import Erdos287.SinglePrimeMoment.TotientMajorant

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve ZeroMomentMellin

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem primeDirichletTerm_eq {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s t : Fin k → ℝ) :
    primeDirichletTerm A U i N x s t =
      if x.1 i = 1 ∧ x.2 i = 1 then
        if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) ∧
            ∀ j, (A.primeSlopes j).Coprime (Nat.lcm (x.1 j) (x.2 j)) then
          ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
            ∏ j, coordinateTotientTerm N (x.1 j) (x.2 j) (s j) (t j) else 0 else 0 := by
  unfold primeDirichletTerm primePairDensity
  split_ifs
  · simp only [divisorMellinFactor, coordinateTotientTerm, oneDivisorFactor,
      Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, mul_inv_rev]
    push_cast
    simp only [Finset.prod_inv_distrib]
    ring
  · simp
  · rfl

theorem primeDirichletTerm_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) (x : (Fin k → ℕ) × (Fin k → ℕ)) (s t : Fin k → ℝ) :
    ‖primeDirichletTerm A U i N x s t‖ ≤
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant k (Real.log N)⁻¹ x := by
  rw [primeDirichletTerm_eq]
  split_ifs
  · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ coordinateTotientTerm_norm_le hN _ _ _ _)) (by positivity)
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tupleTotientMajorant_nonneg _ _ _)
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tupleTotientMajorant_nonneg _ _ _)

/-- A polynomial logarithmic bound uniform in all frequencies, including the totient denominator. -/
theorem markedPrimeFactor_eulerProduct_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N) (s t : Fin k → ℝ) :
    ‖∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p s t‖ ≤
      (1 + Real.log N) ^ (12 * k) := by
  have hφpos : 0 < (preSieveModulus U A.modulus).totient := Nat.totient_pos.mpr (preSieveModulus_pos _ _)
  have hφ : ((preSieveModulus U A.modulus).totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφpos.ne'
  have hφr : ((preSieveModulus U A.modulus).totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφpos.ne'
  have heq : (∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p s t) =
      ((preSieveModulus U A.modulus).totient : ℂ) *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), primeDirichletTerm A U i N x s t := by
    rw [primeDirichletTerm_tsum_eulerProduct A U i hN, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
  rw [heq, norm_mul, Complex.norm_natCast]
  have hsum := primeDirichletTerm_norm_summable A U i hN s t
  calc
    _ ≤ ((preSieveModulus U A.modulus).totient : ℝ) * ∑' x, ‖primeDirichletTerm A U i N x s t‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (Nat.cast_nonneg _)
    _ ≤ ((preSieveModulus U A.modulus).totient : ℝ) *
        ∑' x, ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant k (Real.log N)⁻¹ x := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hsum.tsum_le_tsum (fun x ↦ primeDirichletTerm_norm_le A U i hN x s t)
        ((tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left _)
    _ = (∑' x : ℕ × ℕ, pairTotientMajorant (Real.log N)⁻¹ x) ^ k := by
      rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ hφr, one_mul,
        tupleTotientMajorant_tsum_eq k (inv_pos.mpr (Real.log_pos hN))]
    _ ≤ ((Real.log N + 2) ^ 6) ^ k :=
      pow_le_pow_left₀ (tsum_nonneg (pairTotientMajorant_nonneg _)) (pairTotientMajorant_tsum_bound (Real.log_pos hN)) _
    _ ≤ _ := by
      have hbase : Real.log N + 2 ≤ (1 + Real.log N) ^ 2 := by nlinarith
      calc
        _ ≤ (((1 + Real.log N) ^ 2) ^ 6) ^ k :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hbase 6) k
        _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; omega

end

end Erdos287.SinglePrimeMoment
