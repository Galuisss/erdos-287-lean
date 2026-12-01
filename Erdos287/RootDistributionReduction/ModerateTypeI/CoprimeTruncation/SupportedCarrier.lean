import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.GammaFamily
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Auxiliary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26 actualUnitLabelShortRow unitRootPointKernel
set_option linter.constructorNameAsVariable false

 def gammaBeyondBVSupportedPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock).filter
    (fun p ↦ p.2 ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)

 theorem gammaBeyondBVInterval_squarefree_aux_supported {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock q aux : ℕ) (hp : (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock)
    (hq : Squarefree q) : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock := by
  classical
  have ho : (q, aux) ∈ (((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
      (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).filter
      (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN)) := by
    rw [gammaBeyondBVPair_good_eq_interval_squarefree]
    exact mem_filter.mpr ⟨hp, hq⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(q, aux), (mem_filter.mp ho).1, rfl⟩, (mem_filter.mp ho).2⟩

 theorem unitWFCoprimePoint_filter_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (Aux : Finset ℕ)
    (hAux : ∀ q aux, (q, aux) ∈ P → Squarefree q → aux ∈ Aux) (T S m : ℕ) :
    unitWFCoprimePoint A e N hN f g P T S m =
      unitWFCoprimePoint A e N hN f g (P.filter (fun p ↦ p.2 ∈ Aux)) T S m := by
  classical
  unfold unitWFCoprimePoint
  simp_rw [actualUnitLabelShortRow_eq_point_kernel]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  by_cases hc : r.Coprime s
  · simp only [ite_eq_left hc, one_mul]
    by_cases hsfS : Squarefree s
    · by_cases hsfR : Squarefree r
      · have hsf : Squarefree (r * s) := (Nat.squarefree_mul hc).mpr ⟨hsfR, hsfS⟩
        apply congrArg (fun z : ℂ ↦ squarefreeArithmeticFactor g s * z)
        apply sum_congr rfl
        intro aux ha
        by_cases hp : (r * s, aux) ∈ P
        · have hA := hAux (r * s) aux hp hsf
          simp only [mem_filter, hp, hA, and_self, ite_true]
        · simp only [mem_filter, hp, false_and, ite_false]
      · have hz : squarefreeArithmeticFactor f r = 0 := ite_eq_right hsfR
        simp only [hz, zero_mul, ite_self, sum_const_zero, mul_zero]
    · have hz : squarefreeArithmeticFactor g s = 0 := ite_eq_right hsfS
      simp only [hz, zero_mul]
  · simp only [ite_eq_right hc, zero_mul]

 theorem unitWFCoprimePoint_supported_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (auxBlock mainBlock T S m : ℕ) :
    unitWFCoprimePoint A e N hN f g (gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock) T S m =
      unitWFCoprimePoint A e N hN f g (gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock) T S m :=
  unitWFCoprimePoint_filter_aux A e N hN f g _ _
    (gammaBeyondBVInterval_squarefree_aux_supported A e N hN auxBlock mainBlock) T S m

 theorem actualGammaBeyondBVPoint_WF_supported_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
              (gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock) ⌊U⌋₊ ⌊V⌋₊ m := by
  classical
  obtain ⟨f, g, hfg, he⟩ := actualGammaBeyondBVPoint_WF_M26 A e N hN L R auxBlock mainBlock U V hU hV hUV
  refine ⟨f, g, hfg, ?_⟩
  intro m
  rw [he m]
  apply sum_congr rfl
  intro a ha
  rw [unitWFCoprimePoint_supported_aux]

end

end Erdos287.PairPrimeMoment
