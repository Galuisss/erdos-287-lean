import Erdos287.RootDistributionReduction.ModerateTypeI.Kernel
import Erdos287.RootDistributionReduction.PrefixFactorable

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualGammaUnitHBBox_eq_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block j box X Y =
      ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
        weightedRemainder (gammaTypeICarrier N) (unitHBKernel A e N hN σ block j box X Y)
          (actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N) := by
  rw [actualGammaUnitHBBox_eq_weighted_kernel, actualRhoTwoStageCoefficient_family_M26,
    weightedRemainder_finite_family]

/-- Both WF factors retain the original large-product cutoff, squarefreeness,
all auxiliary root labels, and the sharp HB product boundary. -/
theorem actualGammaUnitHBBox_factorization_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block j box X Y =
        ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
          ∑ r ∈ Icc 1 ⌊U⌋₊, ∑ s ∈ Icc 1 ⌊V⌋₊,
            if r * s ∈ gammaTypeICarrier N then
              f a r * g a s * unitHBKernel A e N hN σ block j box X Y (r * s) else 0 := by
  classical
  choose f g heq hf hg hfn hgn using fun a : RosserFourierIndex N ↦
    actualFamily_rho_wellFactorable_M26 A e N hN L R a U V hU hV hUV
  refine ⟨f, g, fun a ↦ ⟨heq a, hf a, hg a, hfn a, hgn a⟩, ?_⟩
  rw [actualGammaUnitHBBox_eq_family_M26]
  apply sum_congr rfl
  intro a ha
  rw [heq a, weightedRemainder_convolution_eq_bounded _ _ _ _ U V (hf a) (hg a)]

theorem gammaTypeICarrier_factor_conditions {N : ℝ} (hN : 0 < N) {r s : ℕ}
    (h : r * s ∈ gammaTypeICarrier N) :
    0 < r ∧ 0 < s ∧ r.Coprime s ∧ Squarefree r ∧ Squarefree s ∧
      N ^ (49 / 100 : ℝ) < (r : ℝ) * s ∧ (r : ℝ) * s ≤ N ^ (27 / 50 : ℝ) := by
  obtain ⟨hpos, hlo, hhi, hsf⟩ := gammaTypeICarrier_bounds hN h
  have hcop := Nat.squarefree_mul_iff.mp hsf
  exact ⟨Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos,
    hcop.1, hcop.2.1, hcop.2.2, by simpa only [Nat.cast_mul] using hlo,
    by simpa only [Nat.cast_mul] using hhi⟩

end

end Erdos287.PairPrimeMoment
