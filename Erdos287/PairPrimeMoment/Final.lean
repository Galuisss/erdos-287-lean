import Erdos287.PairPrimeMoment.Remainder

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

/-- The remaining input is the explicitly defined finite signed distribution functional. -/
theorem pairWindowMoment_bound_of_distribution {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L)
    (hDistribution : distributionRemainder A e N hN L R ≤ momentRelativeError * pairReference A N L R) :
    pairWindowMoment A e N (one_lt_of_M26_quarter_le hN) L R ≤
      pairMomentCoefficient * pairReference A N L R := by
  calc
    _ ≤ twoStageMoment A e N hN L R := pairWindowMoment_le_twoStageMoment A e N hN L R hNL
    _ = smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R * actualTwoStageMain A e N hN L R +
        distributionRemainder A e N hN L R := twoStageMoment_eq_main_add_remainder A e N hN L R
    _ ≤ (20000 / 5399 + 3 / 10000 : ℝ) * pairReference A N L R + momentRelativeError * pairReference A N L R :=
      add_le_add (actual_twoStageMain_normalized_bound_M26 A e hD hN L R hNL hRN hwindow) hDistribution
    _ = _ := by unfold pairMomentCoefficient; ring

theorem actualSieve_pairWindow_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) :
    A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N hN) (e (.inl 0)) (e (.inl 1)) =
      pairWindowMoment A e N hN (sieveWindowLower N) (sieveWindowUpper N) := by
  unfold pairWindowMoment IntegerTemplate.pairPrimeMoment
  rw [actualSieveSet, finiteSieveWindow, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  unfold actualSieveWeight
  split_ifs <;> simp_all

theorem actualSieve_pair_bound_of_distribution (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j : Fin sieveDimension) (hij : i ≠ j)
    (hDistribution : |distributionRemainder A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN
      (sieveWindowLower N) (sieveWindowUpper N)| ≤ momentRelativeError * actualSievePairReference A N) :
    A.pairPrimeMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i j ≤
      pairMomentCoefficient * actualSievePairReference A N := by
  have heq := actualSieve_pairWindow_eq A (SieveModelIntegral.twoMarkedEquiv i j hij) N (one_lt_of_M26_quarter_le hN)
  simp only [SieveModelIntegral.twoMarkedEquiv_first, SieveModelIntegral.twoMarkedEquiv_second] at heq
  rw [heq]
  obtain ⟨hL, hR, hlength⟩ := sieveWindow_bounds_M26 hN
  exact pairWindowMoment_bound_of_distribution A (SieveModelIntegral.twoMarkedEquiv i j hij) hD hN _ _ hL hR hlength
    ((le_abs_self _).trans hDistribution)

end

end Erdos287.PairPrimeMoment
