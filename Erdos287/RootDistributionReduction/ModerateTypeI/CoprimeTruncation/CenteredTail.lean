import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.CenteredPoint
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def unitWFCoprimeTailPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) : ℂ :=
  ∑ d ∈ Ioc K D, (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m else 0 else 0

theorem unitWFCoprimeTailPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) (hm : 1 ≤ m) :
    ‖unitWFCoprimeTailPoint A e N hN f g P T S K D m‖ ≤
      wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g (Ioc K D) (Icc 1 T) (Icc 1 S) m +
      wfCommonDivisorDensityMass A e N hN f g T S K D := by
  classical
  have hrow (r s : ℕ) :
      ‖∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m else 0‖ ≤
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        (‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f s m 1 aux r‖ +
            actualSplitRootDensityMass A e N hN f s aux r) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro aux ha
    by_cases hp : (r * s, aux) ∈ P
    · rw [ite_eq_left hp]
      exact actualUnitSplitLabelPoint_bound A e N hN f s aux r m hm
    · rw [ite_eq_right hp, norm_zero]
      exact add_nonneg (norm_nonneg _) (actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  unfold unitWFCoprimeTailPoint
  apply (norm_sum_le _ _).trans
  trans ∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S,
    if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
      ((∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f s m 1 aux r‖) +
        ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          actualSplitRootDensityMass A e N hN f s aux r) else 0
  · apply sum_le_sum
    intro d hd
    have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul]
    apply ((mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)).trans
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s hs
    by_cases hdiv : d ∣ r ∧ d ∣ s
    · rw [ite_eq_left hdiv, ite_eq_left hdiv, norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hrow r s) (norm_nonneg (squarefreeArithmeticFactor g s))
      simpa only [sum_add_distrib] using hh
    · rw [ite_eq_right hdiv, ite_eq_right hdiv, norm_zero]
  · unfold wfCommonDivisorPointMass wfCommonDivisorDensityMass
    rw [← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    split_ifs <;> ring

theorem actual_HB_WF_coprime_centered_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (Y D R : ℕ)
    (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N) (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm (e (.inl 0)) R))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
      ‖unitWFCoprimeTailPoint A e N hN f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D m‖) ≤
        N ^ (1 - typeISmoothingExponent / 4) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hH : 2 * (10 ^ 18 + 6) + 3 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 2 * (10 ^ 18 + 6) + 3 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  have hc := actual_HB_WF_commonDivisorCount_tail_M26 A e hD hN f g hf hg hH (Icc 1 T) (Icc 1 S)
    Y D R hYR hRN hDD U j hj hj4 box hbox selection
  have hd := actual_HB_WF_commonDivisorDensity_tail_M26 A e hD hN f g hf hg T S hT hS hTS Y D R hYR hRN U j hj hj4 box hbox selection
  have htwo : (2 : ℝ) ≤ N ^ (typeISmoothingExponent / 4) := by
    have hh : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
      apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
      simp only [pow_one]
      linarith only [one_le_log_of_M26_quarter_le hN]
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent]))
  calc
    _ ≤ ∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
        (wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g
          (Ioc ⌊N ^ typeISmoothingExponent⌋₊ D) (Icc 1 T) (Icc 1 S) m +
          wfCommonDivisorDensityMass A e N hN f g T S ⌊N ^ typeISmoothingExponent⌋₊ D) := by
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (unitWFCoprimeTailPoint_bound A e N hN f g P T S _ D m (mem_Icc.mp hm).1)
        (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 2 * N ^ (1 - typeISmoothingExponent / 2) := by
      simp only [mul_add, sum_add_distrib]
      linarith only [hc, hd]
    _ ≤ N ^ (typeISmoothingExponent / 4) * N ^ (1 - typeISmoothingExponent / 2) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
