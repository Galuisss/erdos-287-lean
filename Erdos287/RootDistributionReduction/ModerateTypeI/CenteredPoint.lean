import Erdos287.RootDistributionReduction.ModerateTypeI.DensityBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem unitRootShortRow_singleton_bound {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (m : ℕ) :
    ‖unitRootShortRow S C q c {1} (fun _ ↦ 1) m‖ ≤
      ‖∑ a ∈ S, C a * (if (m : ZMod q) = (c a : ZMod q) then (1 : ℂ) else 0)‖ +
        (∑ a ∈ S, ‖C a‖) / (q.totient : ℝ) := by
  classical
  have hpoint (a : ι) : (typeIResidueTest q (c a) 1 (m : ℤ) : ℂ) =
      (if (m : ZMod q) = (c a : ZMod q) then (1 : ℂ) else 0) -
        (q.totient : ℂ)⁻¹ * (if IsUnit (m : ZMod q) then 1 else 0) := by
    by_cases ha : (m : ZMod q) = (c a : ZMod q) <;> by_cases hu : IsUnit (m : ZMod q) <;>
      simp only [typeIResidueTest, Int.cast_natCast, Nat.cast_one, mul_one, ha, hu, ite_true, ite_false,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_one, Complex.ofReal_zero, mul_zero, sub_zero]
    all_goals split_ifs <;> rfl
  have he : unitRootShortRow S C q c {1} (fun _ ↦ 1) m =
      (∑ a ∈ S, C a * (if (m : ZMod q) = (c a : ZMod q) then (1 : ℂ) else 0)) -
        ((q.totient : ℂ)⁻¹ * (if IsUnit (m : ZMod q) then 1 else 0) * ∑ a ∈ S, C a) := by
    simp only [unitRootShortRow, unitShortColumn, sum_singleton, one_mul, hpoint,
      mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro a ha
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  by_cases hu : IsUnit (m : ZMod q)
  · simp only [ite_eq_left hu, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
    rw [div_eq_mul_inv, mul_comm (∑ a ∈ S, ‖C a‖)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  · simp only [ite_eq_right hu, mul_zero, zero_mul, norm_zero]
    positivity

attribute [local irreducible] sieveDimension M26

set_option backward.isDefEq.respectTransparency false in
theorem actualUnitLabelPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (q aux m : ℕ) (hm : 1 ≤ m) :
    ‖actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) m‖ ≤
      ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 aux q‖ +
      actualRootDensityMass A e N hN f q aux := by
  classical
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · unfold actualUnitLabelShortRow actualRootDensityMass
    rw [dite_eq_left h, dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRootShortRow_singleton_bound (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1)
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) m
    have hc := rootColumnCoefficient_canonical A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 aux q
      (by simpa only [mul_one] using hm) h.2.1 (Nat.pos_of_ne_zero h.1.ne_zero)
      h.2.2.2.2.1 h.2.2.2.2.2
    have he : (∑ a ∈ retainedAuxiliaryRoots A e aux,
        retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1 a *
          (if (m : ZMod Q) = (canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1 : ZMod Q)
            then (1 : ℂ) else 0)) =
        rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 aux q := by
      rw [hc]
      apply sum_congr rfl
      intro a ha
      simp only [retainedRootWFWeight]
      simp only [ZMod.natCast_eq_natCast_iff, Nat.mul_one m]
      rfl
    rw [he] at hb
    simpa only [Q, mul_one] using hb
  · rw [actualUnitLabelShortRow, dite_eq_right h, norm_zero]
    exact add_nonneg (norm_nonneg _) (actualRootDensityMass_nonneg A e N hN f q aux)

def actualUnitPointOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (m : ℕ) : ℂ :=
  ∑ p ∈ S, actualUnitLabelShortRow A e N hN f 1 p.2 p.1 {1} (fun _ ↦ 1) m

theorem actualUnitPointOnPairs_bound_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (m R : ℕ) (hm : 1 ≤ m) (hMR : m ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N) :
    ‖actualUnitPointOnPairs A e N hN f S m‖ ≤ N ^ (4 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have h4 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hp := actual_root_point_norm_mass_M26 A e hD hN f hf hH (typeIWFCarrier N) m R hm hMR hRN
  have hd := actualRootDensityMass_sum_M26 A e hN f hf hH'
  unfold actualUnitPointOnPairs
  calc
    _ ≤ ∑ p ∈ S, (‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 p.2 p.1‖ +
          actualRootDensityMass A e N hN f p.1 p.2) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun p hp ↦ actualUnitLabelPoint_bound A e N hN f p.1 p.2 m hm))
    _ ≤ ∑ p ∈ typeIWFCarrier N ×ˢ retainedLabelCarrier
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      (‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f 1 m 1 p.2 p.1‖ +
          actualRootDensityMass A e N hN f p.1 p.2) :=
      sum_le_sum_of_subset_of_nonneg hS (fun p hp hnot ↦ add_nonneg (norm_nonneg _)
        (actualRootDensityMass_nonneg A e N hN f p.1 p.2))
    _ ≤ 2 * N ^ (3 / (10 : ℝ) ^ 18) := by
      simp only [sum_product, sum_add_distrib]
      linarith only [hp, hd]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
