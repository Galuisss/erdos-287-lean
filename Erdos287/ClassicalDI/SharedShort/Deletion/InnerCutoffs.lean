import Erdos287.ClassicalDI.SharedShort.Energy
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.BadMask

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open PairPrimeMoment

def shortGcdCutoff (x : ℝ) : ℝ := Real.exp ((Real.log x) ^ (1 / 4 : ℝ))

theorem overlapCutoff_mono {N x : ℝ} (hN : 1 ≤ N) (hNx : N ≤ x) :
    overlapCutoff N ≤ overlapCutoff x := by
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow (Real.log_nonneg hN)
    (Real.log_le_log (zero_lt_one.trans_le hN) hNx) (by norm_num)

theorem shortGcdCutoff_mono {N x : ℝ} (hN : 1 ≤ N) (hNx : N ≤ x) :
    shortGcdCutoff N ≤ shortGcdCutoff x := by
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow (Real.log_nonneg hN)
    (Real.log_le_log (zero_lt_one.trans_le hN) hNx) (by norm_num)

theorem badMask_antitone (stage : SharedTTRegion) {Y₁ Y₂ W₁ W₂ : ℝ}
    (hY : Y₁ ≤ Y₂) (hW : W₁ ≤ W₂) (p q : ℕ × ℕ) (m n : ℕ)
    (h : typeIISharedTTBadMask stage Y₂ W₂ p q m n) :
    typeIISharedTTBadMask stage Y₁ W₁ p q m n := by
  cases stage with
  | aux => exact hY.trans_lt h
  | diagonal => exact h
  | gcd => exact hW.trans_lt h
  | rr => exact ⟨h.1, hY.trans_lt h.2⟩
  | qr => exact hY.trans_lt h
  | rq => exact hY.trans_lt h
  | retained => exact h

end
end Erdos287.ClassicalDI.SharedShort.Deletion
