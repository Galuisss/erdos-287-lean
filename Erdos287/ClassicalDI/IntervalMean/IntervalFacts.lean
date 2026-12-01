import Erdos287.ClassicalDI.IntervalMean.Basic
import Erdos287.SpectralProbe.ExchangeBudget.Pointwise

/-! Cardinal and coefficient-mass bounds for genuine integer intervals in a dyadic window. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe SpectralProbe.ExchangeBudget

theorem interval_card_le {I : Finset ℤ} {P : ℝ} (hP : 1 ≤ P)
    (hI : IsInterval I) (hIP : InWindow I P) : (I.card : ℝ) ≤ 2 * P := by
  obtain ⟨a, b, rfl⟩ := hI
  by_cases hab : a ≤ b
  · have ha := hIP a (mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hb := hIP b (mem_Icc.mpr ⟨hab, le_rfl⟩)
    have hc : (((Icc a b).card : ℕ) : ℤ) = b + 1 - a := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hcR : ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by exact_mod_cast hc
    rw [hcR]
    linarith [ha.1, hb.2]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    simp only [card_empty, Nat.cast_zero]
    linarith

theorem interval_coefficientMass_le {I : Finset ℤ} {P : ℝ} (hP : 1 ≤ P)
    (hI : IsInterval I) (hIP : InWindow I P) : coefficientMass I (fun _ => 1) ≤ 2 * P := by
  have h := interval_card_le hP hI hIP
  simpa only [coefficientMass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

end
end Erdos287.ClassicalDI.IntervalMean
