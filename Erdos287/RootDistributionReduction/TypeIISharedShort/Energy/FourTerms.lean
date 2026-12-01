module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIISharedEnergy_product_four_terms {Q V Y K D L : ℝ}
    (hQ : 0 < Q) (hV : 0 ≤ V) (hY : 1 ≤ Y) (hK : 0 ≤ K)
    (hD : 1 ≤ D) (hL : 1 ≤ L) :
    Q ^ 2 * (Y ^ 2 / Q ^ 2 + Y) *
        (V ^ 2 / Q ^ 2 * L + K * V + 2 * D * K * V * Y) ≤
      3 * D * L * (V ^ 2 * Y ^ 2 / Q ^ 2 + K * V * Y ^ 3 +
        V ^ 2 * Y + K * V * Y ^ 2 * Q ^ 2) := by
  let F := V ^ 2 * Y ^ 2 / Q ^ 2 + V ^ 2 * Y
  let A := K * V * Y ^ 2 + K * V * Y * Q ^ 2
  let B := K * V * Y ^ 3 + K * V * Y ^ 2 * Q ^ 2
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B := by
    have h₁ := mul_le_mul_of_nonneg_left hY (show 0 ≤ K * V * Y ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hY (show 0 ≤ K * V * Y * Q ^ 2 by positivity)
    dsimp [A, B]
    nlinarith only [h₁, h₂]
  have hDL : 1 ≤ D * L := one_le_mul_of_one_le_of_one_le hD hL
  calc
    _ = L * F + A + 2 * D * B := by dsimp [F, A, B]; field_simp <;> ring
    _ ≤ D * L * F + D * L * B + 2 * D * L * B := by
      apply add_le_add
      · exact add_le_add
          (by nlinarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hL0 hF)])
          (hAB.trans (by nlinarith only [mul_le_mul_of_nonneg_right hDL hB]))
      · nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ 2 * D * B by positivity)]
    _ ≤ 3 * D * L * (F + B) := by nlinarith only [mul_nonneg (mul_nonneg hD0 hL0) hF]
    _ = _ := by dsimp [F, B]; ring

theorem typeIISharedEnergy_four_terms {Q V Y K S : ℝ}
    (hQ : 0 < Q) (hV : 0 ≤ V) (hY : Q ^ 2 ≤ Y) (hK : 0 ≤ K) (hS : 0 < S)
    (hKS : K ≤ V / S) (hQY : Q ^ 2 * Y ≤ S) (hQQ : Q ^ 4 ≤ S) :
    V ^ 2 * Y ^ 2 / Q ^ 2 + K * V * Y ^ 3 + V ^ 2 * Y +
        K * V * Y ^ 2 * Q ^ 2 ≤ 4 * (V ^ 2 * Y ^ 2 / Q ^ 2) := by
  have hY0 : 0 ≤ Y := (sq_nonneg Q).trans hY
  have hKS' : K * S ≤ V := (le_div_iff₀ hS).mp hKS
  have hKY : K * (Q ^ 2 * Y) ≤ V :=
    (mul_le_mul_of_nonneg_left hQY hK).trans hKS'
  have hKQ : K * Q ^ 4 ≤ V :=
    (mul_le_mul_of_nonneg_left hQQ hK).trans hKS'
  have h₂ : K * V * Y ^ 3 ≤ V ^ 2 * Y ^ 2 / Q ^ 2 := by
    apply (le_div_iff₀ (pow_pos hQ 2)).mpr
    calc
      _ = (V * Y ^ 2) * (K * (Q ^ 2 * Y)) := by ring
      _ ≤ (V * Y ^ 2) * V := mul_le_mul_of_nonneg_left hKY (by positivity)
      _ = _ := by ring
  have h₃ : V ^ 2 * Y ≤ V ^ 2 * Y ^ 2 / Q ^ 2 := by
    apply (le_div_iff₀ (pow_pos hQ 2)).mpr
    calc
      _ ≤ (V ^ 2 * Y) * Y := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = _ := by ring
  have h₄ : K * V * Y ^ 2 * Q ^ 2 ≤ V ^ 2 * Y ^ 2 / Q ^ 2 := by
    apply (le_div_iff₀ (pow_pos hQ 2)).mpr
    calc
      _ = (V * Y ^ 2) * (K * Q ^ 4) := by ring
      _ ≤ (V * Y ^ 2) * V := mul_le_mul_of_nonneg_left hKQ (by positivity)
      _ = _ := by ring
  linarith only [h₂, h₃, h₄]

end Erdos287.PairPrimeMoment
