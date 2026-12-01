import Erdos287.RootDistributionReduction.ActualUnitBZero
import Erdos287.RootDistributionReduction.PrincipalCoefficientMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualUnitRootPairBZero_zero_left {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hz : f r₁ = 0) : actualUnitRootPairBZero A e N hN f short aux₁ r₁ aux₂ r₂ M V β = 0 := by
  classical
  unfold actualUnitRootPairBZero
  split_ifs
  · simp only [unitRootBZeroSum, retainedRootWFWeight, squarefreeArithmeticFactor_apply, hz,
      ite_self, mul_zero, zero_mul, sum_const_zero]
  · rfl

theorem actualUnitRootPairBZero_zero_right {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hz : f r₂ = 0) : actualUnitRootPairBZero A e N hN f short aux₁ r₁ aux₂ r₂ M V β = 0 := by
  classical
  unfold actualUnitRootPairBZero
  split_ifs
  · simp only [unitRootBZeroSum, retainedRootWFWeight, squarefreeArithmeticFactor_apply, hz,
      ite_self, mul_zero, star_zero, zero_mul, sum_const_zero]
  · rfl

def actualSmoothRowBZero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualUnitRootPairBZero A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

/-- The full actual lambda/WF b=0 row is paid, uniformly for the literal
large-Gamma carrier and the actual independent HB short convolution. -/
theorem actualSmoothRowBZero_hb_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (a q : ℕ) [NeZero q]
    (hshort : (2 : ℝ) ^ (a + 1) ≤ N ^ (3 / 10 : ℝ)) (m : ZMod q)
    (Q : Finset ℕ) (hQ : Q ⊆ (fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ)) (short : ℕ) :
    let V := Ico (2 ^ a) (2 ^ (a + 1))
    let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight U j box selection) a v : ℂ) *
      ZMod.stdAddChar (m * (v : ZMod q))
    ‖actualSmoothRowBZero A e N hN (rootShortFactor Q f short) T V β short M‖ ≤ N ^ (92 / 100 : ℝ) := by
  classical
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hfnorm (r : ℕ) : ‖rootShortFactor Q f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6) :=
    (rootShortFactor_norm Q f short r).trans (hf r)
  have hTcube (r : ℕ) (hr : r ∈ T) : (r : ℝ) ≤ N ^ 3 :=
    (hT r hr).2.trans (by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (27 / 50 : ℝ) ≤ (3 : ℕ)))
  have hbounds (r : ℕ) (hr : rootShortFactor Q f short r ≠ 0) :
      N ^ (49 / 100 : ℝ) ≤ (r * short : ℕ) ∧ ((r * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ) := by
    have hh := hQ (rootShortFactor_support Q f short r hr).2.1
    exact ⟨((Nat.floor_lt (Real.rpow_nonneg hN0.le _)).mp (mem_filter.mp hh).2).le,
      (fusedSieveCarrier_bounds hN1 (mem_filter.mp hh).1).2⟩
  have hcard : ((pairLabelCarrier
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T).card : ℝ) ≤
      N ^ (109 / 100 : ℝ) := by
    rw [pairLabelCarrier_card, Nat.cast_pow, Nat.cast_mul]
    apply (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support).card * T.card)
      (mul_le_mul (actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN))
        (positive_nat_finset_card_le T (by positivity) hT) (Nat.cast_nonneg _) (by positivity)) 2).trans
    rw [← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])
  unfold actualSmoothRowBZero
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ pairLabelCarrier
        (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
          N ^ (-17 / 100 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hm := (mem_pairLabelCarrier _ _ d).mp hd
      by_cases hz₁ : rootShortFactor Q f short (d (false, true)) = 0
      · rw [actualUnitRootPairBZero_zero_left _ _ _ _ _ _ _ _ _ _ _ _ _ hz₁, norm_zero]
        positivity
      by_cases hz₂ : rootShortFactor Q f short (d (true, true)) = 0
      · rw [actualUnitRootPairBZero_zero_right _ _ _ _ _ _ _ _ _ _ _ _ _ hz₂, norm_zero]
        positivity
      exact actualUnitRootPairBZero_hb_M26 A e hD hN hM hB hT₀N hBT U j hj hj4 box hbox selection a q hshort m
        (rootShortFactor Q f short) hfnorm short _ _ _ _ (hT _ hm.2.1).1 (hT _ hm.2.2.2).1
        (hTcube _ hm.2.1) (hTcube _ hm.2.2.2) (hbounds _ hz₁).1 (hbounds _ hz₂).1
        (hbounds _ hz₁).2 (hbounds _ hz₂).2
    _ ≤ N ^ (109 / 100 : ℝ) * N ^ (-17 / 100 : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
