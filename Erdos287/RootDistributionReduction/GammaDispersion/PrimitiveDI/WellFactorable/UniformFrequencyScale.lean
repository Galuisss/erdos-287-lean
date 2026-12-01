import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UniformProductSupport
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

theorem sharedShortUniformDifferenceHeight_pos (a : ℤ) (Kt V Y : ℕ)
    (ha : a ≠ 0) (hKt : 0 < Kt) (hV : 0 < V) (hY : 0 < Y) : 0 < sharedShortUniformDifferenceHeight a Kt V Y := by
  unfold sharedShortUniformDifferenceHeight
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr ha)) hKt) hV) hY

theorem sharedShort_uniform_frequency_round_bound (a : ℤ) (Kt V Y : ℕ) {S L : ℝ}
    (ha : a ≠ 0) (hKt : 0 < Kt) (hV : 0 < V) (hY : 0 < Y) (hS : 0 < S)
    (hKS : (Kt : ℝ) ≤ V / S) (hA : (a.natAbs : ℝ) ≤ L) (j : ℕ)
    (hj : j ≤ secondHRoundIndex (sharedShortUniformDifferenceHeight a Kt V Y : ℝ)) :
    secondHWindowScale j ≤ 2 * max 1 (8 * L * (V : ℝ) ^ 2 * Y / S) := by
  let Z := sharedShortUniformDifferenceHeight a Kt V Y
  have hZ : (1 : ℝ) ≤ Z := by exact_mod_cast sharedShortUniformDifferenceHeight_pos a Kt V Y ha hKt hV hY
  have hr := (secondHRoundHeight_bounds hZ).2
  have hscale : secondHWindowScale j ≤ (3 / 2 : ℝ) * (Z : ℝ) := by
    apply (secondHWindowScale_mono hj).trans
    change (secondHWindowEnd (secondHRoundIndex (Z : ℝ)) : ℝ) / 2 ≤ (3 / 2 : ℝ) * (Z : ℝ)
    change (secondHWindowEnd (secondHRoundIndex (Z : ℝ)) : ℝ) ≤ 3 * (Z : ℝ) at hr
    linarith only [hr]
  have hZR : (Z : ℝ) = 2 * (a.natAbs : ℝ) * Kt * V * Y := by simp only [Z, sharedShortUniformDifferenceHeight, Nat.cast_mul, Nat.cast_ofNat]
  have hL : 0 ≤ L := (Nat.cast_nonneg a.natAbs).trans hA
  have hheight : (3 / 2 : ℝ) * (Z : ℝ) ≤ 3 * L * (V : ℝ) ^ 2 * Y / S := by
    rw [hZR]
    have he := mul_le_mul hA hKS (Nat.cast_nonneg Kt) (by positivity : 0 ≤ L)
    have hh := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ 3 * V * Y by positivity)
    convert hh using 1 <;> ring
  have hnum : 0 ≤ L * (V : ℝ) ^ 2 * Y / S := by positivity
  apply (hscale.trans hheight).trans
  have he := mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 16) hnum
  have hmain : 3 * L * (V : ℝ) ^ 2 * Y / S ≤ 2 * (8 * L * (V : ℝ) ^ 2 * Y / S) := by
    convert he using 1 <;> ring
  exact hmain.trans (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) _) (by norm_num))

 theorem sharedShort_uniform_difference_height_le {Q K V Y S A : ℝ}
    (hQ : 1 ≤ Q) (hK : 0 ≤ K) (hV : 0 ≤ V) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hS : 0 < S)
    (hKS : K ≤ V / S) (hYS : Q ^ 2 * Y ≤ S) : 2 * A * K * V * Y ≤ 2 * A * V ^ 2 := by
  have hQQ : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hYS' : Y ≤ S := (le_mul_of_one_le_left hY hQQ).trans hYS
  have hKY : K * Y ≤ V := (mul_le_mul_of_nonneg_left hYS' hK).trans ((le_div_iff₀ hS).mp hKS)
  have he := mul_le_mul_of_nonneg_left hKY (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hV)
  nlinarith only [he]

end
end Erdos287.PairPrimeMoment
