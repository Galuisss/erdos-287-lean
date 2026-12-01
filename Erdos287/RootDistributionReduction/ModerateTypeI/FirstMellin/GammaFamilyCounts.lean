import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Counts
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaHeightBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

attribute [local irreducible] sieveDimension M26

 theorem typeIFirst_dyadic_subset_card_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (S : Finset ℕ) {K : ℕ} (hS : S ⊆ Icc 1 K) (hK : (K : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices S).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  classical
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNpow : N ≤ N ^ (10 : ℕ) := by
    calc
      _ = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = _ := Real.rpow_natCast N 10
  have hs : dyadicSlices S ⊆ range (dyadicCount (N ^ (10 : ℕ))) := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (dyadicIndex_lt_count
      ((show (z : ℝ) ≤ K by exact_mod_cast (mem_Icc.mp (hS hz)).2).trans hK))
  have hc : ((dyadicSlices S).card : ℝ) ≤ dyadicCount (N ^ (10 : ℕ)) := by
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hl := dyadicCount_budget_M26 (hN.trans hNpow)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hp := regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20)
  rw [pow_one] at hp
  exact (hc.trans hl).trans ((show 2 * (10 * Real.log N) ≤ 100 * Real.log N by
    have hlog := Real.log_nonneg hN1
    nlinarith only [hlog]).trans hp)

 theorem typeIFirst_mu_prefix_card_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (D : ℕ) :
    (((Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊)).card : ℝ) ≤ N ^ typeISmoothingExponent := by
  have hs : (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊) ⊆ Icc 1 ⌊N ^ typeISmoothingExponent⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
  have hh : (((Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊)).card : ℝ) ≤
      (⌊N ^ typeISmoothingExponent⌋₊ : ℝ) := by
    exact_mod_cast (card_le_card hs).trans_eq (by simp : (Icc 1 ⌊N ^ typeISmoothingExponent⌋₊).card = ⌊N ^ typeISmoothingExponent⌋₊)
  exact hh.trans (Nat.floor_le (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _))

 theorem typeIPairDyadicFirstHeight_card_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hA : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hM : 1 ≤ M) (auxBlock mainBlock : ℕ)
    (hc : DispersionExponents.CommonRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    ((dyadicSlices (Icc 1 ⌊typeIPairDyadicFirstHeight A e N M auxBlock mainBlock⌋₊)).card : ℝ) ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  have hy : 0 ≤ typeIPairDyadicFirstHeight A e N M auxBlock mainBlock := by
    exact (by norm_num : (0 : ℝ) ≤ 2).trans (typeIPowerHeight_ge_two (one_lt_of_M26_quarter_le hN).le)
  have hu := typeIPairDyadicFirstHeight_budget_M26 A e hA hN hNx hxN hM auxBlock mainBlock hc
  apply dyadicSlices_Icc_card_budget_M26 hN
  apply (Nat.floor_le hy).trans (hu.trans _)
  rw [← Real.rpow_natCast N 2]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)

 theorem typeIFirst_dyadic_triple_card_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R C V : Finset ℕ) (T S Y : ℕ)
    (hR : R ⊆ Icc 1 T) (hC : C ⊆ Icc 1 S) (hV : V ⊆ Icc 1 Y)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hY : (Y : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices R).card : ℝ) * (dyadicSlices C).card * (dyadicSlices V).card ≤
      N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul (mul_le_mul (typeIFirst_dyadic_subset_card_budget_M26 hN R hR hT)
        (typeIFirst_dyadic_subset_card_budget_M26 hN C hC hS) (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _))
        (typeIFirst_dyadic_subset_card_budget_M26 hN V hV hY) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
