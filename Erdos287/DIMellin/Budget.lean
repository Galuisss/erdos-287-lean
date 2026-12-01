import Erdos287.DIMellin.Geometry

/-! The original coefficient energy and the scalar factor left after Mellin integration. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment DIBilinear DIAverage

def columnEnergy {U V : ℝ} (Q : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℝ :=
  ∑ q : coprimeDyadicPairs U V, ∑ n ∈ frequencyWindow Q, ‖B q n‖ ^ 2

lemma columnEnergy_nonneg {U V : ℝ} (Q : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) : 0 ≤ columnEnergy Q B :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

def blockCoefficient (U V P Q Y D K E G : ℝ) : ℝ :=
  (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * K * D * U *
    Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt E * G

lemma blockCoefficient_nonneg {U V P Q Y D K E G : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E) (hG : 0 ≤ G) :
    0 ≤ blockCoefficient U V P Q Y D K E G := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hL : 1 ≤ U * V := by nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hKY : 0 ≤ 1 + Real.log (2 * Y) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hKL : 0 ≤ 1 + Real.log (2 * (U * V)) := by linarith [Real.log_nonneg (show 1 ≤ 2 * (U * V) by linarith)]
  unfold blockCoefficient
  positivity

end
end Erdos287.DIMellin
