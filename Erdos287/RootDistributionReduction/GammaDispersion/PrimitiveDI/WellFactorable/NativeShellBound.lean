import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellZero
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26

namespace SharedShortNativeShellData

variable {N : ℝ} (g : SharedShortNativeShellData N)

theorem off_frequency_bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SpectralProbe.SingleExchange.RadialGap L.pos s I hI) (negativeW : Bool) :
    ‖∑ negativeH : Bool, ∑ j ∈ range (g.hIndex + 1), g.signedSource negativeH negativeW j‖ ≤
      N ^ ((10 + 4 * (g.κ : ℝ)) * DITail.omega) * g.mainSize := by
  have hN0 := pos_of_M26_quarter_le hN
  have h2N : (2 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  have hsize0 : 0 ≤ g.mainSize := zero_le_one.trans (g.mainSize_one hN)
  let Z := N ^ ((8 + 4 * (g.κ : ℝ)) * DITail.omega) * g.mainSize
  have hZ0 : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hN0.le _) hsize0
  calc
    _ ≤ ∑ negativeH : Bool, ‖∑ j ∈ range (g.hIndex + 1), g.signedSource negativeH negativeW j‖ := norm_sum_le _ _
    _ ≤ ∑ negativeH : Bool, ∑ j ∈ range (g.hIndex + 1), ‖g.signedSource negativeH negativeW j‖ :=
      sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ negativeH : Bool, ∑ j ∈ range (g.hIndex + 1), Z := by
      apply sum_le_sum
      intro negativeH hnegativeH
      exact sum_le_sum fun j hj ↦ g.signed_source_bound hN hgap negativeH negativeW hj
    _ = (2 : ℝ) * ((g.hIndex + 1 : ℕ) : ℝ) * Z := by
      simp only [sum_const, nsmul_eq_mul, card_range, card_univ, Fintype.card_bool, Nat.cast_ofNat]
      ring
    _ ≤ (N ^ DITail.omega * N ^ DITail.omega) * Z :=
      mul_le_mul_of_nonneg_right (mul_le_mul h2N (g.hIndex_count hN) (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)) hZ0
    _ = _ := by
      dsimp only [Z]
      rw [← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      congr 1
      ring

theorem bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SpectralProbe.SingleExchange.RadialGap L.pos s I hI) (negativeW : Bool) :
    ‖g.source negativeW‖ ≤ N ^ ((12 + 4 * (g.κ : ℝ)) * DITail.omega) * g.mainSize := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hsize1 := g.mainSize_one hN
  have hsize0 := zero_le_one.trans hsize1
  let Z := N ^ ((10 + 4 * (g.κ : ℝ)) * DITail.omega) * g.mainSize
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hN1 (by
      have hk : (0 : ℝ) ≤ g.κ := Nat.cast_nonneg _
      dsimp [DITail.omega]
      positivity)) hsize1
  have hzero : ‖g.frequency negativeW 0‖ ≤ Z := by
    apply (g.zero_bound hN negativeW).trans
    apply mul_le_mul_of_nonneg_right _ hsize0
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hk : (0 : ℝ) ≤ g.κ := Nat.cast_nonneg _
    dsimp [DITail.omega]
    nlinarith only [hk]
  have hoff := g.off_frequency_bound hN hgap negativeW
  have htail : ‖g.source negativeW - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd g.hIndex), g.frequency negativeW h‖ ≤ Z :=
    (g.tail_bound hN negativeW).trans ((Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : (-80 : ℝ) ≤ 0)).trans hZ1)
  have he := sharedShortPhysicalBlock_signed_rounded_decomposition g.D g.C g.T g.U g.v negativeW g.hIndex g.B
  change g.source negativeW = g.frequency negativeW 0 +
    (∑ negativeH : Bool, ∑ j ∈ range (g.hIndex + 1), g.signedSource negativeH negativeW j) +
    (g.source negativeW - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd g.hIndex), g.frequency negativeW h) at he
  have hthree : (3 : ℝ) ≤ N ^ (2 * DITail.omega) := by
    apply ((by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)).trans
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])
  calc
    _ ≤ 3 * Z := by
      rw [he]
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_add_le _ _) le_rfl).trans
      have hh := add_le_add (add_le_add hzero hoff) htail
      nlinarith only [hh]
    _ ≤ N ^ (2 * DITail.omega) * Z := mul_le_mul_of_nonneg_right hthree (zero_le_one.trans hZ1)
    _ = _ := by
      dsimp only [Z]
      rw [← mul_assoc, ← Real.rpow_add hN0]
      congr 1
      congr 1
      ring

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
