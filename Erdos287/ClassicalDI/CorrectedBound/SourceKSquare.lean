import Erdos287.ClassicalDI.CorrectedBound.SourceSquare
import Erdos287.ClassicalDI.CorrectedBound.Monomials

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def sourceSquareConstant : ℝ :=
  20480000 + 32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000)

theorem sourceSquareConstant_pos : 0 < sourceSquareConstant := by
  unfold sourceSquareConstant
  positivity

theorem source_square_from_mass {U V P Q Cgeo D Y F E R : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hR : 1 ≤ R)
    (hZ : 0 < (U * V) ^ 2 / P)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤ R * (U * V) * P) :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ^ 2 ≤
      sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E := by
  let B₀ := D ^ 2 * U ^ 2 * (V * P) * E
  let W₀ := (1 + Real.log (2 * Y)) ^ 2 * classicalGain (U * V) V Cgeo ^ 2
  have hB : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hlog : 1 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hlog2 : 1 ≤ (1 + Real.log (2 * Y)) ^ 2 := by nlinarith
  have hG : 1 ≤ classicalGain (U * V) V Cgeo := le_max_left _ _
  have hG2 : 1 ≤ classicalGain (U * V) V Cgeo ^ 2 := by nlinarith
  have hW : 1 ≤ W₀ := one_le_mul_of_one_le_of_one_le hlog2 hG2
  have hRW : 1 ≤ R * W₀ := one_le_mul_of_one_le_of_one_le hR hW
  have hpq := two_windows_factor_le hU hV hP.le hQ.le hPL hQL
  have hfirst : 5120000 * D ^ 2 * U ^ 2 * (V * P) *
      ((1 + P / (U * V)) * (1 + Q / (U * V))) * E ≤
      20480000 * R * W₀ * B₀ := by
    have hh := mul_le_mul_of_nonneg_left hpq
      (show 0 ≤ 5120000 * B₀ by positivity)
    have hh' := mul_le_mul_of_nonneg_left hRW
      (show 0 ≤ 20480000 * B₀ by positivity)
    apply (show _ ≤ 20480000 * B₀ by convert hh using 1 <;> dsimp only [B₀] <;> ring).trans
    convert hh' using 1 <;> ring
  have hq : 1 + Q / (U * V) ≤ 2 := by
    have hh := (div_le_one (mul_pos hU hV)).mpr hQL
    linarith
  have hm := mul_le_mul hmass hq (show 0 ≤ 1 + Q / (U * V) by positivity)
    (show 0 ≤ R * (U * V) * P by positivity)
  have hmul := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
      classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
      (Real.exp 301000 + 100000000) * E by positivity)
  have hsecond :
      16 * (Real.exp 200) ^ 2 * (1 + Real.log (2 * Y)) ^ 2 *
        classicalGain (U * V) V Cgeo ^ 2 * D ^ 2 * U *
        firstMassBudget U V P ((U * V) ^ 2 / P) F hZ *
        (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E ≤
      (32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000)) * R * W₀ * B₀ := by
    dsimp only [B₀, W₀]
    convert hmul using 1 <;> ring
  apply (sourceGeometryBudget_square hU hV hP hQ hD hY hF hE hZ).trans
  have hh := add_le_add hfirst hsecond
  dsimp only [B₀, W₀] at hh
  dsimp only [sourceSquareConstant]
  convert hh using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
