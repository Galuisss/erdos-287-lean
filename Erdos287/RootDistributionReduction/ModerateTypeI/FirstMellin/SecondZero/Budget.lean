import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Native
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem secondZero_polylog_M26 {N V W : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hV : 1 ≤ V) (hW : 1 ≤ W) (hVN : 4 * V ≤ N ^ (3 : ℕ)) (hWN : W ≤ N ^ (3 : ℕ)) :
    80000 * (1 + Real.log W) ^ 3 * (1 + Real.log (4 * V)) ^ 3 ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  have hL := one_le_log_of_M26_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hN
  have hlog {x : ℝ} (hx : 1 ≤ x) (hxN : x ≤ N ^ (3 : ℕ)) :
      1 + Real.log x ≤ 100 * Real.log N := by
    have hh := Real.log_le_log (by linarith : 0 < x) hxN
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hc : (80000 : ℝ) ≤ (100 * Real.log N) ^ (4 : ℕ) := by
    apply (by norm_num : (80000 : ℝ) ≤ 100 ^ (4 : ℕ)).trans
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hw0 : 0 ≤ 1 + Real.log W := by linarith [Real.log_nonneg hW]
  have hv0 : 0 ≤ 1 + Real.log (4 * V) := by
    linarith [Real.log_nonneg (show 1 ≤ 4 * V by linarith)]
  have ht0 : 0 ≤ 100 * Real.log N := by linarith
  calc
    _ ≤ (100 * Real.log N) ^ (4 : ℕ) * (100 * Real.log N) ^ (3 : ℕ) *
        (100 * Real.log N) ^ (3 : ℕ) := by
      exact mul_le_mul
        (mul_le_mul hc (pow_le_pow_left₀ hw0 (hlog hW hWN) 3)
          (pow_nonneg hw0 _) (pow_nonneg ht0 _))
        (pow_le_pow_left₀ hv0 (hlog (by linarith) hVN) 3)
        (pow_nonneg hv0 _) (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg ht0 _))
    _ = (100 * Real.log N) ^ (10 : ℕ) := by ring
    _ ≤ _ := regular_polylog_budget_M26 hN (by norm_num)

theorem secondZero_native_M26 {N D C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 0 ≤ D) (hC : 0 < C)
    (f : ArithmeticFunction ℂ) (d R₀ H₀ : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀)
    (hH₀ : 0 < H₀) (ξ : ℝ) (R H : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (hA : A ≠ 0)
    (u : ℕ+) (Cs : Finset ℕ+)
    (hVN : 4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2) ≤ N ^ (3 : ℕ))
    (hWN : 4 * (A.natAbs : ℝ) * R₀ * H₀ ≤ N ^ (3 : ℕ)) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C {u}
      (typeISecondNativeModuli d R H F α β) ((typeISecondNativeFrequencies A R H F α β).erase 0)
      Cs (fun _ v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w) 0‖ ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) * D ^ 2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) *
        typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A := by
  have hV : 1 ≤ (d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.mul_pos (pow_pos hd _) (pow_pos hR₀ _)))
  have hW : 1 ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀ := by
    have ha : 0 < A.natAbs := Int.natAbs_pos.mpr hA
    exact_mod_cast (Nat.succ_le_iff.mpr (by positivity : 0 < 4 * A.natAbs * R₀ * H₀))
  let E := typeIFirstCoefficientEnergy f d R₀ H₀ ξ
    (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
      typeIFirstRowCarrier R H F α β) A) A
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ 80000 * D ^ 2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) *
        (1 + Real.log (4 * (A.natAbs : ℝ) * R₀ * H₀)) ^ 3 *
        (1 + Real.log (4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2))) ^ 3 * E :=
      secondZero_native_norm_sq_le _ hD hC f d R₀ H₀ hd hR₀ hH₀ ξ R H hR hH F α β A hA u Cs
    _ = (D ^ 2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) * E) *
        (80000 * (1 + Real.log (4 * (A.natAbs : ℝ) * R₀ * H₀)) ^ 3 *
          (1 + Real.log (4 * ((d : ℝ) ^ 2 * (R₀ : ℝ) ^ 2))) ^ 3) := by ring
    _ ≤ (D ^ 2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) * E) *
        N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left (secondZero_polylog_M26 hN hV hW hVN hWN) (by positivity)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
