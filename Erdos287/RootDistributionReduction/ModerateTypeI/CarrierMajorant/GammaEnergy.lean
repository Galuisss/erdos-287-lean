import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FamilyCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

theorem gammaBeyondBVHBBox_complete_energy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (auxBlock mainBlock : ℕ) (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm (e (.inl 0)) T₀)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (X Y : ℕ) (hY : (Y : ℝ) ≤ N ^ (2 : ℕ))
    (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ∃ f g : RosserFourierIndex N → ArithmeticFunction ℂ,
      (∀ a, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f a * g a ∧
        (∀ r, f a r ≠ 0 → (r : ℝ) ≤ U) ∧ (∀ s, g a s ≠ 0 → (s : ℝ) ≤ V) ∧
        (∀ r, ‖f a r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
        (∀ s, ‖g a s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))) ∧
      ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
        ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
          (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) σ block j box X Y‖ ^ 2 ≤
        N ^ (3 / (10 : ℝ) ^ 18 + 2 * sieveDelta) *
          ∑ a : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) a‖ *
            ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
              ∑ d ∈ dyadicSlices (Icc 1 ⌊V⌋₊), ∑ c ∈ dyadicSlices (Icc 1 Y),
                (((2 : ℝ) ^ d * (2 : ℝ) ^ c) * N ^ (6 / (10 : ℝ) ^ 18)) *
                  actualBeyondBVBlockEnergy A e N hN (f a) aux c d (Icc 1 ⌊U⌋₊) (Icc 1 Y)
                    (fun u v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
                      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) else 0) := by
  classical
  obtain ⟨f, g, hfg, hΓ⟩ := gammaBeyondBVHBBox_eq_WFBlocks_M26 A e N hN L R auxBlock mainBlock
    σ block j box X Y U V hU hV hUV
  refine ⟨f, g, hfg, ?_⟩
  let β : ℕ → ℕ → ℂ := fun u v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) else 0
  let F : RosserFourierIndex N → ℕ → ℕ → ℕ → ℂ := fun a aux d c ↦
    actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux (dyadicHBCutoff block) j box
      (hbBoxOuterSelection σ block j box) c d (f a) (g a) (Icc 1 ⌊U⌋₊) (Icc 1 Y) β
  have hΓgood : gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
      ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) σ block j box X Y =
      ∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
        ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
          ∑ d ∈ dyadicSlices (Icc 1 ⌊V⌋₊), ∑ c ∈ dyadicSlices (Icc 1 Y), F a aux d c := by
    apply hΓ.trans
    apply sum_congr rfl
    intro a ha
    apply congrArg (fun z : ℂ ↦ rosserFamilyCoefficient (N := N) (largeRosserLevel N) a * z)
    symm
    apply sum_subset (filter_subset _ _)
    intro aux ha hn
    have hbad : aux ∉ combinedBVAuxiliaryLabels A e N hN := fun h ↦ hn (mem_filter.mpr ⟨ha, h⟩)
    obtain ⟨p, hp, hpa⟩ := mem_image.mp ha
    have haux : aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support := by
      rw [← hpa]
      exact (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    apply sum_eq_zero
    intro d hd
    apply sum_eq_zero
    intro c hc
    exact actualBeyondBVRowBlock_bad_aux A e N hN auxBlock mainBlock aux (dyadicHBCutoff block) j box
      (hbBoxOuterSelection σ block j box) c d (f a) (g a) (Icc 1 ⌊U⌋₊) (Icc 1 Y) β haux hbad
  have hlen := gammaWFSplit_lengths_le_square_M26 hN hU hV hUV
  have hfloor : (⌊V⌋₊ : ℝ) ≤ N ^ (2 : ℕ) := (Nat.floor_le (by linarith only [hV])).trans hlen.2
  have hNc : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) := by
    have hN1 := (one_lt_of_M26_quarter_le hN).le
    nlinarith only [hN1, sq_nonneg (N - 1)]
  have hT : ∀ r ∈ Icc 1 ⌊U⌋₊, (r : ℝ) ≤ N ^ (3 : ℕ) := by
    intro r hr
    exact ((show (r : ℝ) ≤ ⌊U⌋₊ by exact_mod_cast (mem_Icc.mp hr).2).trans
      (Nat.floor_le (by linarith only [hU]))).trans (hlen.1.trans hNc)
  have hb (a : RosserFourierIndex N) (aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
      (d : ℕ) (hd : d ∈ dyadicSlices (Icc 1 ⌊V⌋₊)) (c : ℕ) (hc : c ∈ dyadicSlices (Icc 1 Y)) :
      ‖F a aux d c‖ ^ 2 ≤ (((2 : ℝ) ^ d * (2 : ℝ) ^ c) * N ^ (6 / (10 : ℝ) ^ 18)) *
        actualBeyondBVBlockEnergy A e N hN (f a) aux c d (Icc 1 ⌊U⌋₊) (Icc 1 Y) β := by
    have haux := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha
    exact actualBeyondBVRowBlock_complete_c_majorant_M26 A e hD hN auxBlock mainBlock aux haux.1 haux.2
      hB hT₀N hBT (dyadicHBCutoff block) j hj hj4 box hbox (hbBoxOuterSelection σ block j box) c d
      (dyadicSlices_Icc_upper_scale_M26 hN hY hc) (dyadicSlices_Icc_upper_scale_M26 hN hfloor hd)
      (f a) (g a) (hfg a).2.2.2.2 (Icc 1 ⌊U⌋₊) (Icc 1 Y) hT β
  rw [hΓgood]
  apply (gammaFamily_aux_dyadic_cauchy_M26 A e hN auxBlock mainBlock ⌊V⌋₊ Y hfloor hY F).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply sum_le_sum
  intro aux haux
  apply sum_le_sum
  intro d hd
  exact sum_le_sum fun c hc ↦ hb a aux haux d hd c hc

end

end Erdos287.PairPrimeMoment
