import BombieriVinogradov.Assembly.VaughanMeanValue.RealEndpoint.Main

/-! The explicit primitive-character mean estimate used in A2. -/

namespace Erdos287

open BombieriVinogradov.VaughanMeanValue

/-- Vaughan's maximal Mangoldt mean, with the explicit absolute constant `200000`. -/
theorem vaughanMeanValue_explicit (x : ℝ) (Q : ℕ) (hx : 2 ≤ x) (hQ : 1 ≤ Q) :
    primitivePsiMean x Q ≤
      200000 * ((x + x ^ (5 / 6 : ℝ) * (Q : ℝ) +
        x ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) * Real.log (x * (Q : ℝ)) ^ 3) := by
  rw [primitivePsiMean_eq_vaughanMean]
  have hnatural := vaughanMean_le_sourceScale_nat (Nat.floor x) Q
    (Nat.le_floor hx) hQ
  have hmajorant := naturalMajorant_le_basicMeanValueMajorant x Q hx hQ
  calc
    vaughanMean (Nat.floor x) Q ≤
        200000 * vaughanSourceScale (Nat.floor x) Q *
          vaughanLogScale (Nat.floor x) Q ^ 3 := hnatural
    _ = 200000 * (vaughanSourceScale (Nat.floor x) Q *
          vaughanLogScale (Nat.floor x) Q ^ 3) := by ring
    _ ≤ 200000 * basicMeanValueMajorant x Q :=
      mul_le_mul_of_nonneg_left hmajorant (by norm_num)

end Erdos287
