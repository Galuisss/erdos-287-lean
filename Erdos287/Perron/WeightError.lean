import Erdos287.Perron.Moebius

/-! Endpoint error for finite coefficient sums and weights between zero and one. -/

noncomputable section

open Complex Real Finset

namespace Erdos287.Perron

/-- A finite smoothing weight changes only the terms in its endpoint window. -/
theorem norm_weighted_partialSum_sub_le {a : ℕ → ℂ} {w : ℕ → ℝ} {A T Y : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hTY : T ≤ Y)
    (ha : ∀ n ∈ Icc 1 ⌊Y⌋₊, ‖a n‖ ≤ A)
    (hw : ∀ n ∈ Icc 1 ⌊Y⌋₊, 0 ≤ w n ∧ w n ≤ 1)
    (hone : ∀ n ∈ Icc 1 ⌊T⌋₊, w n = 1) :
    ‖(∑ n ∈ Icc 1 ⌊Y⌋₊, a n * (w n : ℂ)) - ∑ n ∈ Icc 1 ⌊T⌋₊, a n‖ ≤
      A * (Y - T + 1) := by
  have hfloor : ⌊T⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hTY
  have hsub : Icc 1 ⌊T⌋₊ ⊆ Icc 1 ⌊Y⌋₊ := Icc_subset_Icc le_rfl hfloor
  have hlow : ∑ n ∈ Icc 1 ⌊T⌋₊, a n * (w n : ℂ) = ∑ n ∈ Icc 1 ⌊T⌋₊, a n := by
    apply sum_congr rfl
    intro n hn
    simp [hone n hn]
  rw [← sum_sdiff hsub, hlow, add_sub_cancel_right]
  have hnorm : ‖∑ n ∈ Icc 1 ⌊Y⌋₊ \ Icc 1 ⌊T⌋₊, a n * (w n : ℂ)‖ ≤
      (Icc 1 ⌊Y⌋₊ \ Icc 1 ⌊T⌋₊).card * A := by
    have hterm : ∀ n ∈ Icc 1 ⌊Y⌋₊ \ Icc 1 ⌊T⌋₊, ‖a n * (w n : ℂ)‖ ≤ A := by
      intro n hn
      have hnY := (mem_sdiff.mp hn).1
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hw n hnY).1]
      calc ‖a n‖ * w n ≤ A * 1 :=
             mul_le_mul (ha n hnY) (hw n hnY).2 (hw n hnY).1 hA
           _ = A := mul_one _
    simpa only [nsmul_eq_mul] using (norm_sum_le _ _).trans
      (sum_le_card_nsmul _ _ A hterm)
  apply hnorm.trans
  have hcard : (Icc 1 ⌊Y⌋₊ \ Icc 1 ⌊T⌋₊).card = ⌊Y⌋₊ - ⌊T⌋₊ := by
    rw [card_sdiff, inter_eq_left.mpr hsub]
    simp
  rw [hcard, Nat.cast_sub hfloor, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hA
  have hyfloor := Nat.floor_le (hT.trans hTY)
  have htfloor := Nat.lt_floor_add_one T
  linarith

end Erdos287.Perron
