import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.PairFibres
import Erdos287.RootDistributionReduction.ModerateTypeI.PairFactorization

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

/-- The original Gamma HB box, including its literal pair/BV cutoff, is a
finite WF family of the actual singleton-aux primitive sharp rows. -/
theorem gammaUnitHBBoxOnPairs_auxRows_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ∈ gammaTypeICarrier N)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y =
        ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
          ∑ aux ∈ S.image Prod.snd, ∑ short ∈ Icc 1 ⌊V⌋₊,
            squarefreeArithmeticFactor (g a) short * ∑ u ∈ Icc 1 Y,
              (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
                actualAuxUnitShortRow A e N hN (rootShortFactor (unitPairMainFibre S aux) (f a) short)
                  {aux} (Icc 1 ⌊U⌋₊) (Icc 1 Y)
                  (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
                    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
                    else 0) short u := by
  classical
  choose f g heq hf hg hfn hgn using fun a : RosserFourierIndex N ↦
    actualFamily_rho_wellFactorable_M26 A e N hN L R a U V hU hV hUV
  refine ⟨f, g, fun a ↦ ⟨heq a, hf a, hg a, hfn a, hgn a⟩, ?_⟩
  rw [gammaUnitHBBoxOnPairs_eq_weighted_kernel A e N hN L R S hS,
    actualRhoTwoStageCoefficient_family_M26, weightedRemainder_finite_family]
  apply sum_congr rfl
  intro a ha
  rw [heq a]
  apply congrArg (fun z : ℂ ↦ rosserFamilyCoefficient (N := N) (largeRosserLevel N) a * z)
  exact unitPairKernel_convolution_eq_auxRows A e N hN S
    (fun p hp ↦ (mem_filter.mp (hS p hp)).2.2) (f a) (g a) U V (hf a) (hg a) σ block j box X Y

end

end Erdos287.PairPrimeMoment
