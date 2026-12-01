import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.SplitPointMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem wfCommonDivisorPointMass_eq_zero_off_tail {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f g : ArithmeticFunction ℂ)
    (R S : Finset ℕ) (Y K D m : ℕ) (hm : m ∈ Icc 1 Y)
    (hnot : m ∉ affineSquareDivisorTail Y (A.primeSlopes (e (.inl 1)))
      (templateRootDifference A (e (.inl 0)) (e (.inl 1))) K D) :
    wfCommonDivisorPointMass A U e lam f g (Ioc K D) R S m = 0 := by
  classical
  apply sum_eq_zero
  intro d hd
  apply sum_eq_zero
  intro r hr
  apply sum_eq_zero
  intro s hs
  by_cases hdiv : d ∣ r ∧ d ∣ s
  · rw [ite_eq_left hdiv]
    have hz (aux : ℕ) : rootColumnCoefficient A U e lam f s m 1 aux r = 0 := by
      by_contra hc
      exact hnot (rootColumnCoefficient_large_common_divisor_mem_tail A U e lam f Y K D s m aux r d
        hm hd hdiv.1 hdiv.2 hc)
    simp only [hz, norm_zero, sum_const_zero, mul_zero]
  · rw [ite_eq_right hdiv]

theorem affineSquareDivisorTail_subset (Y B : ℕ) (A : ℤ) (K D : ℕ) :
    affineSquareDivisorTail Y B A K D ⊆ Icc 1 Y := by
  intro m hm
  obtain ⟨d, hd, hdm⟩ := mem_biUnion.mp hm
  exact (mem_filter.mp hdm).1

attribute [local irreducible] sieveDimension M26

theorem actual_wfCommonDivisorPointMass_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (hH : 2 * H + 3 ≤ sieveDimension) (L T S : Finset ℕ) (m R : ℕ)
    (hm : 1 ≤ m) (hMR : m ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N) :
    wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g L T S m ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  let z := primeClassParameter A (e (.inl 0)) m
  have hz : (z : ℝ) ≤ 10 * N :=
    (show (z : ℝ) ≤ R by exact_mod_cast primeClassParameter_le_of_form_endpoint A _ hMR).trans hRN
  have hτ : ((A.primeForm (e (.inl 1)) z).divisors.card : ℝ) ^ (2 * H + 3) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    divisor_pow_le_tiny_rpow_M26 hN ((Nat.zero_le z).trans_lt (primeForm_gt_variable A _ _))
      (primeForm_cube_bound_M26 A hD hN _ hz) hH
  have hret : ((retainedDivisorTupleBox A e z).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (retainedDivisorTupleBox_card_le_full A e z).trans (affine_divisorProduct_tiny_M26 A hD hN hz)
  apply (wfCommonDivisorPointMass_bound A _ e _ f g
    (abs_sieveMarkedCoefficients_le_one e N (one_lt_of_M26_quarter_le hN)) hf hg L T S m hm).trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul hτ (pow_le_pow_left₀ (Nat.cast_nonneg _) hret 2) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]; congr 1; ring

theorem actual_wfCommonDivisorPointMass_sum_M26 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (hH : 2 * H + 3 ≤ sieveDimension) (T S : Finset ℕ) (Y K D R : ℕ) (hK : 0 < K)
    (hYR : Y ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 10 * N) :
    (∑ m ∈ Icc 1 Y, wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f g (Ioc K D) T S m) ≤
        N ^ (3 / (10 : ℝ) ^ 18) * ((Y : ℝ) / K + D) := by
  classical
  let E := affineSquareDivisorTail Y (A.primeSlopes (e (.inl 1)))
    (templateRootDifference A (e (.inl 0)) (e (.inl 1))) K D
  have hs : E ⊆ Icc 1 Y := affineSquareDivisorTail_subset _ _ _ _ _
  have he : (Icc 1 Y).filter (fun m ↦ m ∈ E) = E := by
    ext m
    exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨hs h, h⟩⟩
  calc
    _ ≤ ∑ m ∈ Icc 1 Y, if m ∈ E then N ^ (3 / (10 : ℝ) ^ 18) else 0 := by
      apply sum_le_sum
      intro m hm
      by_cases hmE : m ∈ E
      · rw [ite_eq_left hmE]
        exact actual_wfCommonDivisorPointMass_M26 A e hD hN f g hf hg hH (Ioc K D) T S m R
          (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hYR) hRN
      · rw [ite_eq_right hmE, wfCommonDivisorPointMass_eq_zero_off_tail A _ e _ f g T S Y K D m hm hmE]
    _ = N ^ (3 / (10 : ℝ) ^ 18) * E.card := by rw [← sum_filter, he]; simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (affineSquareDivisorTail_card _ _ _ _ _ hK)
      (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)

end

end Erdos287.PairPrimeMoment
