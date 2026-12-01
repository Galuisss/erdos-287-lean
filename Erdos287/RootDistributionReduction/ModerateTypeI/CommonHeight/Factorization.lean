import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Gamma
import Erdos287.RootDistributionReduction.ModerateTypeI.PairFactorization

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

theorem actualUnitLabelCommonTruncation_eq_mul_zeta {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (ψ : SchwartzMap ℝ ℂ) (M : ℝ) (aux q v : ℕ) (hSq : Squarefree q) :
    actualUnitLabelCommonTruncation A e N hN f ψ M aux q v =
      f q * actualUnitLabelCommonTruncation A e N hN ArithmeticFunction.zeta ψ M aux q v := by
  classical
  unfold actualUnitLabelCommonTruncation
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    simp only [unitRootCommonTruncation, retainedRootWFWeight, squarefreeArithmeticFactor_apply,
      ite_eq_left hSq, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hSq.ne_zero,
      Nat.cast_one, mul_one, mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro h hh
    ring
  · simp only [dite_eq_right h, mul_zero]

theorem actualTypeIJointHBCommonTruncation_eq_pair_zeta {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ) (hS : ∀ p ∈ S, Squarefree p.1) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i) (X Y : ℕ) :
    actualTypeIJointHBCommonTruncation A e N hN f S mainBlock σ block j box i hM X Y =
      ∑ p ∈ S, f p.1 * actualTypeIJointHBCommonTruncation A e N hN ArithmeticFunction.zeta {p} mainBlock σ block j box i hM X Y := by
  classical
  unfold actualTypeIJointHBCommonTruncation
  simp only [sum_singleton, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro v hv
  rw [actualUnitLabelCommonTruncation_eq_mul_zeta A e N hN f _ _ p.2 p.1 v (hS p hp)]
  ring

def gammaCommonKernelOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (S : Finset (ℕ × ℕ)) (mainBlock : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i) (X Y q : ℕ) : ℂ := by
  classical
  exact ∑ p ∈ S.filter (fun p ↦ p.1 = q),
    actualTypeIJointHBCommonTruncation A e N hN ArithmeticFunction.zeta {p} mainBlock σ block j box i hM X Y

theorem actualGammaCommonTruncation_eq_weighted_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ) (hS : ∀ p ∈ S, p.1 ∈ gammaTypeICarrier N) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i) (X Y : ℕ) :
    actualTypeIJointHBCommonTruncation A e N hN (gammaLargeCoefficient A e N hN L R) S mainBlock σ block j box i hM X Y =
      weightedRemainder (S.image Prod.fst) (gammaCommonKernelOnPairs A e N hN S mainBlock σ block j box i hM X Y)
        (actualRhoTwoStageCoefficient A e N hN L R) := by
  classical
  rw [actualTypeIJointHBCommonTruncation_eq_pair_zeta A e N hN _ S mainBlock
    (fun p hp ↦ (gammaTypeICarrier_bounds (pos_of_M26_quarter_le hN) (hS p hp)).2.2.2)]
  have he : (∑ p ∈ S, gammaLargeCoefficient A e N hN L R p.1 *
      actualTypeIJointHBCommonTruncation A e N hN ArithmeticFunction.zeta {p} mainBlock σ block j box i hM X Y) =
      ∑ p ∈ S, actualRhoTwoStageCoefficient A e N hN L R p.1 *
        actualTypeIJointHBCommonTruncation A e N hN ArithmeticFunction.zeta {p} mainBlock σ block j box i hM X Y := by
    apply sum_congr rfl
    intro p hp
    rw [gammaLargeCoefficient_apply, ite_eq_left (mem_filter.mp (hS p hp)).2.1]
  rw [he]
  have hmap : ∀ p ∈ S, p.1 ∈ S.image Prod.fst := fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  unfold weightedRemainder gammaCommonKernelOnPairs
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

theorem actualGammaCommonTruncation_factorization_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (S : Finset (ℕ × ℕ)) (mainBlock : ℕ) (hS : ∀ p ∈ S, p.1 ∈ gammaTypeICarrier N) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i) (X Y : ℕ)
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      actualTypeIJointHBCommonTruncation A e N hN (gammaLargeCoefficient A e N hN L R) S mainBlock σ block j box i hM X Y =
        ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
          ∑ r ∈ Icc 1 ⌊U⌋₊, ∑ s ∈ Icc 1 ⌊V⌋₊,
            if r * s ∈ S.image Prod.fst then
              f a r * g a s * gammaCommonKernelOnPairs A e N hN S mainBlock σ block j box i hM X Y (r * s) else 0 := by
  classical
  choose f g heq hf hg hfn hgn using fun a : RosserFourierIndex N ↦
    actualFamily_rho_wellFactorable_M26 A e N hN L R a U V hU hV hUV
  refine ⟨f, g, fun a ↦ ⟨heq a, hf a, hg a, hfn a, hgn a⟩, ?_⟩
  rw [actualGammaCommonTruncation_eq_weighted_kernel A e N hN L R S mainBlock hS,
    actualRhoTwoStageCoefficient_family_M26, weightedRemainder_finite_family]
  apply sum_congr rfl
  intro a ha
  rw [heq a, weightedRemainder_convolution_eq_bounded _ _ _ _ U V (hf a) (hg a)]

end

end Erdos287.PairPrimeMoment
