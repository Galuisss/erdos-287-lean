import Erdos287.ClassicalDI.IntervalMean.InverseFourier
import Erdos287.ClassicalDI.IntervalMean.Abel
import Erdos287.Kloosterman

/-! Actual complete Kloosterman rectangles and their Abel-twisted interval columns. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset Kloosterman

def inverseRectangle {q : ℕ} [NeZero q] (A B : ℤ) (M N : ℕ) : ℂ :=
  ∑ u : (ZMod q)ˣ,
    intervalFourier q A M (u : ZMod q) * intervalFourier q B N (↑u⁻¹ : ZMod q)

theorem inverseRectangle_eq_kloosterman {q : ℕ} [NeZero q] (A B : ℤ) (M N : ℕ) :
    inverseRectangle (q := q) A B M N =
      ∑ j ∈ range M, ∑ k ∈ range N,
        Kloosterman.sum q ((A : ZMod q) + (j : ZMod q)) ((B : ZMod q) + (k : ZMod q)) := by
  unfold inverseRectangle intervalFourier Kloosterman.sum
  simp only [sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro u hu
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

def twistedIntervalFourier {q : ℕ} [NeZero q] (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod q) : ℂ :=
  ∑ j ∈ range M, logPhase t ((A : ℝ) + j) *
    ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))

theorem twistedIntervalFourier_length {q : ℕ} [NeZero q] (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod q) :
    ‖twistedIntervalFourier A M t u‖ ≤ M := by
  unfold twistedIntervalFourier
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, logPhase_norm, stdAddChar_norm, one_mul, sum_const,
    card_range, nsmul_eq_mul, mul_one]
  exact le_rfl

theorem twistedIntervalFourier_signed {q : ℕ} [NeZero q] {A : ℤ} (hA : 0 < A)
    (M : ℕ) (t : ℝ) (u : ZMod q) (hu : u ≠ 0)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ)) :
    ‖twistedIntervalFourier A M t u‖ ≤
      (1 + |t| * Real.log 2) * min (M : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ)) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  let C := min (M : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ))
  have hC : 0 ≤ C := le_min (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hp (k : ℕ) (hk : k ≤ M) :
      ‖∑ j ∈ range k, ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))‖ ≤ C := by
    exact (signedRepresentative_fourier_min A k u hu).trans
      (min_le_min (by exact_mod_cast hk) le_rfl)
  have h := norm_sum_range_logPhase_smul_le
    (fun j => ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))) t hA0 M hM hC hp
  simpa only [twistedIntervalFourier, smul_eq_mul, C] using h

end
end Erdos287.ClassicalDI.IntervalMean
