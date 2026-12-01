import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.DensityMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem wfCommonDivisorDensityMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (R S K D : ℕ) :
    0 ≤ wfCommonDivisorDensityMass A e N hN f g R S K D := by
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro r hr
  apply sum_nonneg
  intro s hs
  split_ifs
  · exact mul_nonneg (norm_nonneg _) (sum_nonneg fun aux ha ↦ actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  · exact le_rfl

theorem actual_HB_WF_commonDivisorDensity_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (Y D R : ℕ)
    (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length (A.primeForm (e (.inl 0)) R))
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m *
      wfCommonDivisorDensityMass A e N hN f g T S ⌊N ^ typeISmoothingExponent⌋₊ D) ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hY := (show (Y : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hYR).trans
    (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
  have hK : 0 < ⌊N ^ typeISmoothingExponent⌋₊ := by
    have hx : (1 : ℝ) ≤ N ^ typeISmoothingExponent :=
      Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
    exact Nat.lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) (Nat.le_floor (by simpa only [Nat.cast_one] using hx))
  have hB : 0 < A.primeForm (e (.inl 0)) R := (Nat.zero_le _).trans_lt (primeForm_gt_variable A _ _)
  have hdens := actual_wfCommonDivisorDensityMass_M26 A e hN f g hf hg T S ⌊N ^ typeISmoothingExponent⌋₊ D hT hS hTS hK
  calc
    _ ≤ ∑ _m ∈ Icc 1 Y, N ^ (5 / (10 : ℝ) ^ 18) *
        wfCommonDivisorDensityMass A e N hN f g T S ⌊N ^ typeISmoothingExponent⌋₊ D := by
      apply sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_right
      · apply hbProductAbsoluteWeight_M26 A hD hN (e (.inl 0)) hB hRN le_rfl U j hj hj4 box hbox selection m (mem_Icc.mp hm).1
        exact ((show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hY).trans
          (by rw [← Real.rpow_natCast N 3]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      · exact wfCommonDivisorDensityMass_nonneg A e N hN f g _ _ _ _
    _ = (Y : ℝ) * N ^ (5 / (10 : ℝ) ^ 18) *
        wfCommonDivisorDensityMass A e N hN f g T S ⌊N ^ typeISmoothingExponent⌋₊ D := by simp [mul_assoc]
    _ ≤ (Y : ℝ) * N ^ (5 / (10 : ℝ) ^ 18) * (N ^ (7 / (10 : ℝ) ^ 18) / ⌊N ^ typeISmoothingExponent⌋₊) :=
      mul_le_mul_of_nonneg_left hdens (by positivity)
    _ = N ^ (12 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊) := by
      have he : N ^ (5 / (10 : ℝ) ^ 18) * N ^ (7 / (10 : ℝ) ^ 18) = N ^ (12 / (10 : ℝ) ^ 18) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      rw [← he]
      ring
    _ ≤ N ^ (100 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + (0 : ℕ)) := by
      simp only [Nat.cast_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    _ ≤ _ := typeISquareDivisorTail_power_budget_M26 (D := 0) hN hY
      (by simpa only [Nat.cast_zero] using Real.rpow_nonneg hN0.le (3 / 5 : ℝ))

end

end Erdos287.PairPrimeMoment
