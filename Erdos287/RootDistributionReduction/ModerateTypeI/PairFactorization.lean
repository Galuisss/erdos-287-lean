import Erdos287.RootDistributionReduction.ModerateTypeI.BeyondBVExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def gammaHBKernelOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y q : ℕ) : ℂ := by
  classical
  exact ∑ p ∈ S.filter (fun p ↦ p.1 = q), unitHBRootKernel A e N hN q p.2 σ block j box X Y

theorem gammaUnitHBBoxOnPairs_eq_weighted_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ∈ gammaTypeICarrier N) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y =
      weightedRemainder (S.image Prod.fst) (gammaHBKernelOnPairs A e N hN S σ block j box X Y)
        (actualRhoTwoStageCoefficient A e N hN L R) := by
  classical
  unfold gammaUnitHBBoxOnPairs
  simp_rw [actualUnitRootHBBox_eq_kernel]
  rw [squarefree_gammaLargeCoefficient]
  have hgamma (p : ℕ × ℕ) (hp : p ∈ S) : gammaLargeCoefficient A e N hN L R p.1 =
      actualRhoTwoStageCoefficient A e N hN L R p.1 := by
    rw [gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp (hS p hp)).2.1]
  have heq : (∑ p ∈ S, gammaLargeCoefficient A e N hN L R p.1 *
      unitHBRootKernel A e N hN p.1 p.2 σ block j box X Y) =
      ∑ p ∈ S, actualRhoTwoStageCoefficient A e N hN L R p.1 *
        unitHBRootKernel A e N hN p.1 p.2 σ block j box X Y := by
    apply sum_congr rfl
    intro p hp
    rw [hgamma p hp]
  rw [heq]
  have hmap : ∀ p ∈ S, p.1 ∈ S.image Prod.fst := fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  unfold weightedRemainder gammaHBKernelOnPairs
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

/-- The true pair cutoff, including the BV complement, survives the complete WF factorization. -/
theorem gammaUnitHBBoxOnPairs_factorization_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
          ∑ r ∈ Icc 1 ⌊U⌋₊, ∑ s ∈ Icc 1 ⌊V⌋₊,
            if r * s ∈ S.image Prod.fst then
              f a r * g a s * gammaHBKernelOnPairs A e N hN S σ block j box X Y (r * s) else 0 := by
  classical
  choose f g heq hf hg hfn hgn using fun a : RosserFourierIndex N ↦
    actualFamily_rho_wellFactorable_M26 A e N hN L R a U V hU hV hUV
  refine ⟨f, g, fun a ↦ ⟨heq a, hf a, hg a, hfn a, hgn a⟩, ?_⟩
  rw [gammaUnitHBBoxOnPairs_eq_weighted_kernel A e N hN L R S hS,
    actualRhoTwoStageCoefficient_family_M26, weightedRemainder_finite_family]
  apply sum_congr rfl
  intro a ha
  rw [heq a, weightedRemainder_convolution_eq_bounded _ _ _ _ U V (hf a) (hg a)]

end

end Erdos287.PairPrimeMoment
