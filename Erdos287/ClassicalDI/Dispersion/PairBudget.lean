import Erdos287.ClassicalDI.SieveModel.TwoStage

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel

attribute [local irreducible] sieveDimension M0 blockSize

theorem thousand_le_of_quarter_le {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 1000 ≤ N := by
  have hk : 1 ≤ sieveDimension ^ 10 := Nat.one_le_of_lt (pow_pos sieveDimension_pos _)
  have hl := Threshold.two_pow_le_log_of_quarter_le (e := 10) (by omega) hN
  exact (by norm_num : (1000 : ℝ) ≤ 2 ^ (10 : ℕ)).trans
    (hl.trans (Real.log_le_self (Threshold.pos_of_quarter_le hN).le))

def PairMainTermBudget : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N),
    ∀ (i j : Fin sieveDimension) (hij : i ≠ j),
      sourceMass A (SieveModelIntegral.twoMarkedEquiv i j hij) N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N) *
          actualMain A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN
            (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N) ≤
        (2 / bs + 3 / 10000) * pairReference A N

def PairMomentBudget : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N),
    ∀ (i j : Fin sieveDimension), i ≠ j →
      A.pairPrimeMoment (sieveSet A N)
        (weight A N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) i j ≤
          (2 / bs + 3 / 10000 + momentError) * pairReference A N

theorem actualSieve_pairWindow_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) :
    A.pairPrimeMoment (sieveSet A N) (weight A N hN) (e (.inl 0)) (e (.inl 1)) =
      A.pairPrimeMoment (Ioc (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N))
        (weight A N hN) (e (.inl 0)) (e (.inl 1)) := by
  unfold IntegerTemplate.pairPrimeMoment
  rw [sieveSet, Template145.finiteSieveWindow, sum_filter]
  apply sum_congr rfl
  intro r hr
  unfold weight
  split_ifs <;> simp_all

theorem pairMomentBudget_of_distribution
    (hmain : PairMainTermBudget) (hdist : SieveModel.PairRootDistribution) : PairMomentBudget := by
  intro A hD N hN i j hij
  have heq := actualSieve_pairWindow_eq A (SieveModelIntegral.twoMarkedEquiv i j hij) N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
  simp only [SieveModelIntegral.twoMarkedEquiv_first, SieveModelIntegral.twoMarkedEquiv_second] at heq
  rw [heq]
  have hNlarge := thousand_le_of_quarter_le hN
  simpa only [SieveModelIntegral.twoMarkedEquiv_first, SieveModelIntegral.twoMarkedEquiv_second,
    pairReference] using
      pairWindowMoment_bound_of_D1 A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN _ _
        (Template145.sieveWindow_bounds hNlarge).1 (hmain A hD N hN i j hij) (hdist A hD N hN i j hij)

end

end Erdos287.ClassicalDI.Dispersion
