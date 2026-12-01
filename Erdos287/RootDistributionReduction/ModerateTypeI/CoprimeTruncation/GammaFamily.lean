import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.GammaPoint

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualGammaBeyondBVPoint_WF_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R auxBlock mainBlock : ℕ) [NeZero (codeModulus N)] (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      ∀ m, actualUnitPointOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
        ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) m =
          ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
            unitWFCoprimePoint A e N hN (f a) (g a)
              (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) ⌊U⌋₊ ⌊V⌋₊ m := by
  classical
  choose f g heq hf hg hfn hgn using fun a : RosserFourierIndex N ↦
    actualFamily_rho_wellFactorable_M26 A e N hN L R a U V hU hV hUV
  refine ⟨f, g, fun a ↦ ⟨heq a, hf a, hg a, hfn a, hgn a⟩, ?_⟩
  intro m
  rw [actualGammaBeyondBVPoint_eq_interval]
  rw [actualUnitPointOnPairs_eq_squarefree_weighted_kernel A e N hN _ _ (by
    intro p hp
    exact (mem_filter.mp ((mem_gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock p.1 p.2).mp hp).2.1).1)]
  rw [actualRhoTwoStageCoefficient_family_M26, weightedRemainder_finite_family]
  apply sum_congr rfl
  intro a ha
  rw [heq a]
  apply congrArg (fun z : ℂ ↦ rosserFamilyCoefficient (N := N) (largeRosserLevel N) a * z)
  exact (unitWFCoprimePoint_eq_weighted_convolution A e N hN (f a) (g a)
    (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) U V (hf a) (hg a) m).symm

end

end Erdos287.PairPrimeMoment
