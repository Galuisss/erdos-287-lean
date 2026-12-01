import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.PointBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

 theorem actual_wfCommonDivisorPointMass_cube_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (hH : 2 * H + 3 ≤ sieveDimension) (L T S : Finset ℕ) (m : ℕ)
    (hm : 1 ≤ m) (hmN : (m : ℝ) ≤ N ^ (3 : ℕ)) :
    wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g L T S m ≤ N ^ (9 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNN : N ≤ N ^ (3 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hN1 (by norm_num : (1 : ℕ) ≤ 3)
  have hN' : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N ^ (3 : ℕ) := hN.trans hNN
  let z := primeClassParameter A (e (.inl 0)) m
  have hz : (z : ℝ) ≤ 10 * N ^ (3 : ℕ) := by
    have hh : z ≤ m := (Nat.div_le_self _ _).trans (Nat.sub_le m 1)
    have hzm : (z : ℝ) ≤ m := by exact_mod_cast hh
    linarith only [hzm, hmN, pow_nonneg hN0.le 3]
  have hτ := divisor_pow_le_tiny_rpow_M26 hN'
    ((Nat.zero_le z).trans_lt (primeForm_gt_variable A (e (.inl 1)) z))
    (primeForm_cube_bound_M26 A hD hN' (e (.inl 1)) hz) hH
  have hret := (retainedDivisorTupleBox_card_le_full A e z).trans (affine_divisorProduct_tiny_M26 A hD hN' hz)
  have he : (N ^ (3 : ℕ)) ^ (1 / (10 : ℝ) ^ 18) = N ^ (3 * DITail.omega) := by
    rw [← Real.rpow_natCast N 3, ← Real.rpow_mul hN0.le]
    congr 1
  rw [he] at hτ hret
  apply (wfCommonDivisorPointMass_bound A _ e _ f g
    (abs_sieveMarkedCoefficients_le_one e N (one_lt_of_M26_quarter_le hN)) hf hg L T S m hm).trans
  calc
    _ ≤ N ^ (3 * DITail.omega) * (N ^ (3 * DITail.omega)) ^ 2 :=
      mul_le_mul hτ (pow_le_pow_left₀ (Nat.cast_nonneg _) hret 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; congr 1; ring

 theorem actual_wfCommonDivisorPointMass_cube_sum_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (hH : 2 * H + 3 ≤ sieveDimension) (T S : Finset ℕ) (Y K D : ℕ) (hK : 0 < K)
    (hYN : (Y : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ m ∈ Icc 1 Y, wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g (Ioc K D) T S m) ≤
        N ^ (9 * DITail.omega) * ((Y : ℝ) / K + D) := by
  classical
  let E := affineSquareDivisorTail Y (A.primeSlopes (e (.inl 1)))
    (templateRootDifference A (e (.inl 0)) (e (.inl 1))) K D
  have hs : E ⊆ Icc 1 Y := affineSquareDivisorTail_subset _ _ _ _ _
  have he : (Icc 1 Y).filter (fun m ↦ m ∈ E) = E := by
    ext m
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨hs h, h⟩⟩
  calc
    _ ≤ ∑ m ∈ Icc 1 Y, if m ∈ E then N ^ (9 * DITail.omega) else 0 := by
      apply sum_le_sum
      intro m hm
      by_cases hmE : m ∈ E
      · rw [ite_eq_left hmE]
        exact actual_wfCommonDivisorPointMass_cube_M26 A e hD hN f g hf hg hH (Ioc K D) T S m
          (mem_Icc.mp hm).1 ((show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hYN)
      · rw [ite_eq_right hmE, wfCommonDivisorPointMass_eq_zero_off_tail A _ e _ f g T S Y K D m hm hmE]
    _ = N ^ (9 * DITail.omega) * E.card := by rw [← sum_filter, he]; simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (affineSquareDivisorTail_card _ _ _ _ _ hK)
      (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)

end

end Erdos287.PairPrimeMoment
