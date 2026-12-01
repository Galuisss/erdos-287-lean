import Erdos287.DITail.Cell
import Erdos287.DITail.SquareTail
import Erdos287.DIPoisson.Truncation

namespace Erdos287.DITail

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

/-- The coefficient mass counting each actual modulus cell. -/
def cellL1 (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℝ :=
  ∑ a ∈ DIPoisson.blockCells Us Vs F Cs, ‖B a.1.1 a.1.2 a.2.1‖

/-- Absolute Fourier truncation for the actual DI block. -/
theorem block_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 2 ≤ H) (hY : 0 ≤ Y) (C : ℝ)
    (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (hqD : ∀ v ∈ Vs, ∀ c ∈ Cs, (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs F Cs B - ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h‖ ≤
      20 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H * cellL1 Us Vs F Cs B := by
  let K := 5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * cellL1 Us Vs F Cs B
  have hL : 0 ≤ cellL1 Us Vs F Cs B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith)).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold DIPoisson.blockFrequency
    calc
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency
            (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
            D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1‖ *
            (5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_product.mp ha
        have hav := (mem_product.mp ha'.1).2
        have hac := (mem_product.mp ha'.2).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (cellFrequency_tail_bound r j hj hj2 hD (by linarith) hY C _ _ _ _ _
            (hqD _ hav _ hac) hh) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; dsimp [K, cellL1]; ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
        ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
          D C Us Vs F Cs B h.val‖ :=
      DIPoisson.blockCount_truncation_norm_le _ _ hD C Us Vs F Cs B ⌊H⌋₊
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B |>.subtype _).tsum_le_tsum
        hpoint (hs.mul_left K)
    _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp; ring

end

end Erdos287.DITail
