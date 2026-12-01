import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Auxiliary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

private theorem sum_weighted_factor {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (q : ℝ) :
    (∑ i ∈ S, a i * (q * b i)) = q * ∑ i ∈ S, a i * b i := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem finite_triple_cauchy (S D C : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    ‖∑ s ∈ S, ∑ d ∈ D, ∑ c ∈ C, F s d c‖ ^ 2 ≤
      (S.card : ℝ) * D.card * C.card * ∑ s ∈ S, ∑ d ∈ D, ∑ c ∈ C, ‖F s d c‖ ^ 2 := by
  calc
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, ‖∑ d ∈ D, ∑ c ∈ C, F s d c‖ ^ 2 := finite_auxiliary_cauchy S _
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, ((D.card : ℝ) * C.card) *
        ∑ d ∈ D, ∑ c ∈ C, ‖F s d c‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ finite_product_cauchy D C (F s)) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem gammaFamily_aux_dyadic_cauchy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (auxBlock mainBlock K Y : ℕ)
    (hK : (K : ℝ) ≤ N ^ (2 : ℕ)) (hY : (Y : ℝ) ≤ N ^ (2 : ℕ))
    (F : RosserFourierIndex N → ℕ → ℕ → ℕ → ℂ) :
    ‖∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a *
      ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
        ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), F a aux d c‖ ^ 2 ≤
      N ^ (3 / (10 : ℝ) ^ 18 + 2 * sieveDelta) *
        ∑ a : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) a‖ *
          ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
            ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), ‖F a aux d c‖ ^ 2 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hcount : ((gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock).card : ℝ) *
      (dyadicSlices (Icc 1 K)).card * (dyadicSlices (Icc 1 Y)).card ≤
        N ^ (2 * sieveDelta + 2 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ N ^ (2 * sieveDelta) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
        exact mul_le_mul (mul_le_mul (gammaBeyondBVAuxCarrier_card_M26 A e N hN auxBlock mainBlock)
          (dyadicSlices_Icc_card_budget_M26 hN hK) (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _))
          (dyadicSlices_Icc_card_budget_M26 hN hY) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have hi (a : RosserFourierIndex N) :
      ‖∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
        ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), F a aux d c‖ ^ 2 ≤
        N ^ (2 * sieveDelta + 2 / (10 : ℝ) ^ 18) *
          ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
            ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), ‖F a aux d c‖ ^ 2 :=
    (finite_triple_cauchy _ _ _ (F a)).trans (mul_le_mul_of_nonneg_right hcount
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hf := gammaFamily_block_cauchy_M26 hN (fun a ↦
    ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
      ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), F a aux d c)
  calc
    _ ≤ _ := hf
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) *
        ∑ a : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) a‖ *
          (N ^ (2 * sieveDelta + 2 / (10 : ℝ) ^ 18) *
            ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
              ∑ d ∈ dyadicSlices (Icc 1 K), ∑ c ∈ dyadicSlices (Icc 1 Y), ‖F a aux d c‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hi a) (norm_nonneg _))
        (Real.rpow_nonneg hN0.le _)
    _ = _ := by
      have he : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * sieveDelta + 2 / (10 : ℝ) ^ 18) =
          N ^ (3 / (10 : ℝ) ^ 18 + 2 * sieveDelta) := by
        rw [← Real.rpow_add hN0]; congr 1; ring
      rw [sum_weighted_factor, ← mul_assoc, he]

end

end Erdos287.PairPrimeMoment
