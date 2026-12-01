import Erdos287.ClassicalDI.IntervalMean.RectangleMean
import Erdos287.SpectralProbe.PositiveLevels

/-! The full positive-modulus rectangle mean, including modulus one. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe
open scoped Classical

theorem modulus_one_rectangle_bound (A B : ℤ) (M N : ℕ) (t : ℝ) :
    ‖positiveTwistedRectangle (1 : ℕ+) A B M N t‖ ≤ (M : ℝ) * N := by
  have hc : (modulusUnits (1 : ℕ+)).card = 1 := by
    unfold modulusUnits
    simp only [card_univ, PNat.one_coe]
    exact @Fintype.card_unique ((ZMod 1)ˣ) (uniqueOfSubsingleton (1 : (ZMod 1)ˣ)) _
  unfold positiveTwistedRectangle
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _u ∈ modulusUnits (1 : ℕ+), (M : ℝ) * N := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul]
      exact mul_le_mul (positive_column_length _ A M t _) (positive_column_length _ B N t _)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hc, Nat.cast_one, one_mul]

theorem complete_twisted_rectangle_mean {K : ℕ} (hK : 0 < K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ positiveLevelRange K, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N t‖) ≤
      (M : ℝ) * N + (twistFactor t) ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let S := (positiveLevelRange K).erase (1 : ℕ+)
  have h1 : (1 : ℕ+) ∈ positiveLevelRange K := (mem_positiveLevelRange _ _).mpr hK
  have hlo (q : ℕ+) (hq : q ∈ S) : 2 ≤ (q : ℕ) := by
    have hh := mem_erase.mp hq
    have hn := q.pos
    have hne : (q : ℕ) ≠ 1 := by
      intro he
      exact hh.1 (PNat.coe_injective he)
    omega
  have hhi (q : ℕ+) (hq : q ∈ S) : (q : ℕ) ≤ K :=
    (mem_positiveLevelRange _ _).mp (mem_erase.mp hq).2
  have h := twisted_rectangle_modulus_mean hK S hlo hhi hA hB M N t hM hN
  have he := sum_erase_add (positiveLevelRange K)
    (fun q => (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) * ‖positiveTwistedRectangle q A B M N t‖) h1
  rw [← he]
  have hfirst : ((((1 : ℕ+) : ℕ).divisors.card : ℝ) / (((1 : ℕ+) : ℕ) : ℝ)) = 1 := by simp
  rw [hfirst, one_mul]
  linarith [modulus_one_rectangle_bound A B M N t]

end
end Erdos287.ClassicalDI.IntervalMean
