import Erdos287.RootDistributionReduction.FiniteConvolution
import Erdos287.RootDistributionReduction.HBProductBoxes
import Erdos287.PairPrimeMoment.FactorableRemainder

open scoped Classical

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper LinearSieve

theorem weightedRemainder_convolution_eq_bounded (f g : ArithmeticFunction ℂ) (Q : Finset ℕ)
    (E : ℕ → ℂ) (X Y : ℝ)
    (hf : ∀ n, f n ≠ 0 → (n : ℝ) ≤ X) (hg : ∀ n, g n ≠ 0 → (n : ℝ) ≤ Y) :
    weightedRemainder Q E (f * g) =
      ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, ∑ s ∈ Finset.Icc 1 ⌊Y⌋₊,
        if r * s ∈ Q then f r * g s * E (r * s) else 0 := by
  unfold weightedRemainder
  rw [complex_convolution_weighted_sum_eq_pairs]
  let P := productPairDomain Q
  let T := Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊Y⌋₊
  have he : P.filter (fun p ↦ p ∈ T) = T.filter (fun p ↦ p ∈ P) := by
    ext p
    simp only [Finset.mem_filter, and_comm]
  calc
    _ = ∑ p ∈ P.filter (fun p ↦ p ∈ T), f p.1 * g p.2 * E (p.1 * p.2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnT
      have hnot : p ∉ T := fun h ↦ hnT (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hp0 := mem_productPairDomain.mp hp
      have hz : f p.1 = 0 ∨ g p.2 = 0 := by
        by_contra hh
        push Not at hh
        exact hnot (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp0.1, Nat.le_floor (hf _ hh.1)⟩,
          Finset.mem_Icc.mpr ⟨hp0.2.1, Nat.le_floor (hg _ hh.2)⟩⟩)
      rcases hz with hf | hg
      · rw [hf, zero_mul, zero_mul]
      · rw [hg, mul_zero, zero_mul]
    _ = _ := by
      rw [he, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
      have hs0 : 0 < s := (Finset.mem_Icc.mp hs).1
      simp only [P, mem_productPairDomain, hr0, hs0, true_and]

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def rootPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L t q : ℕ) : ℂ :=
  ∑ d ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support,
    ∑ f ∈ (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)).support,
      (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) d : ℂ) *
        (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN) f : ℂ) *
          (divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L q d f t -
            (LinearSieve.primeDensity q : ℂ) *
              divisorRootPrimePrefix A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L 1 d f t)

theorem rootRangeVonMangoldtPrefix_eq_weightedRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (t : ℕ) :
    rootRangeVonMangoldtPrefix A e N hN L R Q t =
      weightedRemainder Q (rootPrefixError A e N hN L t)
        (twoStageArithmeticCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N) (primeCutoff N) N) := by
  unfold rootRangeVonMangoldtPrefix rangeLabels labelCoefficient rootPrefixError weightedRemainder
  simp only [Finset.sum_product, Complex.ofReal_mul]
  rw [sum_rotate_three]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← twoStageCoefficient_ofReal_eq_original (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) q]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro f hf
  change _ = (actualCoefficient A e N hN L R q : ℂ) * _
  ring

/-- The full actual signed Λ-prefix, on any of the three q ranges, uses the
original finite well-factorable family and the same explicit CRT-label error. -/
theorem rootRangeVonMangoldtPrefix_eq_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (t : ℕ) [NeZero (codeModulus N)] :
    rootRangeVonMangoldtPrefix A e N hN L R Q t =
      ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
        weightedRemainder Q (rootPrefixError A e N hN L t) (actualFamilyWeight A e N hN L R a) := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hPN : ∀ p ∈ largeStagePrimes N, (p : ℝ) ≤ N := by
    intro p hp
    have hpZ := (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1
    have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) := Nat.lt_ceil.mp hpZ
    exact hpz.le.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))
  rw [rootRangeVonMangoldtPrefix_eq_weightedRemainder]
  have he := twoStage_weightedRemainder_eq_M26 (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) (primeCutoff N)
    (fun p hp ↦ (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1) hN hPN
    (fun _ hp ↦ largeStagePrimes_middle_le hp) Q (rootPrefixError A e N hN L t)
  convert he using 1
  apply Finset.sum_congr (by ext a; simp)
  intro a ha
  rfl

/-- Actual factors at any chosen R,S scale, together with the complete finite
CRT-label error evaluated at q=r*s. -/
theorem actualFamily_prefix_factorization_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (t : ℕ) [NeZero (codeModulus N)] (a : RosserFourierIndex N)
    (X Y : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X * Y = N ^ DispersionExponents.sieveLevel) :
    ∃ f g : ArithmeticFunction ℂ, actualFamilyWeight A e N hN L R a = f * g ∧
      (∀ r, f r ≠ 0 → (r : ℝ) ≤ X) ∧ (∀ s, g s ≠ 0 → (s : ℝ) ≤ Y) ∧
      (∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 3)) ∧
      (∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 3)) ∧
      weightedRemainder Q (rootPrefixError A e N hN L t) (actualFamilyWeight A e N hN L R a) =
        ∑ r ∈ Finset.Icc 1 ⌊X⌋₊, ∑ s ∈ Finset.Icc 1 ⌊Y⌋₊,
          if r * s ∈ Q then f r * g s * rootPrefixError A e N hN L t (r * s) else 0 := by
  obtain ⟨f, g, heq, hf, hg, hfn, hgn⟩ := actualFamilyWeight_wellFactorable_M26 A e N hN L R a X Y hX hY hXY
  refine ⟨f, g, heq, hf, hg, hfn, hgn, ?_⟩
  rw [heq]
  exact weightedRemainder_convolution_eq_bounded f g Q _ X Y hf hg

end

end Erdos287.PairPrimeMoment
