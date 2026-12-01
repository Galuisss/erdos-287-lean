import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.Rectangle
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ScaledCoefficient
import Erdos287.RootDistributionReduction.TypeIISmoothDomain

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions AffineDivisorMean
open scoped Classical

attribute [local irreducible] sieveDimension M26 preSieveCutoff sieveMarkedCoefficients
  rootPairLabelCoefficient rootColumnCoefficient

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "D" => A.primeSlopes (e (Sum.inl (1 : Fin 2)))

theorem actualShared_rectangle_label_support
    (f : ℕ → ArithmeticFunction ℂ) {C : Finset ℕ}
    (hC : C ⊆ Ico (2 ^ b) (2 ^ (b + 1))) {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1))
    {z : Index} (hz : z ∈ typeIISharedRectangle Y C (Ico (2 ^ a) (2 ^ (a + 1))))
    (d : LabelRole → ℕ)
    (hc : rootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
      (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d ≠ 0) :
    typeIISharedScaleIndex D z ∈ (R).domain ∧
      d ∈ squarefreeLabelTuples ((R).labelValue (typeIISharedScaleIndex D z)) := by
  have hmem := typeIISharedRectangle_mem.mp hz
  have hpair := rootPairLabelCoefficient_support A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
    (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d hc
  have hleft := rootColumn_fixed_short_data A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
    (f z.2.1) z.2.1 z.1 z.2.2.1 _ _ hpair.1
  have hright := rootColumn_fixed_short_data A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
    (f z.2.1) z.2.1 z.1 z.2.2.2 _ _ hpair.2
  have houter : D * z.1 ∈ Icc 1 (2 * D * 2 ^ c) := by
    apply mem_Icc.mpr
    refine ⟨Nat.mul_pos (A.primeSlopes_pos _) (mem_Icc.mp hmem.1).1, ?_⟩
    calc
      D * z.1 ≤ D * 2 ^ (c + 1) := Nat.mul_le_mul_left D ((mem_Icc.mp hmem.1).2.trans hY)
      _ = 2 * D * 2 ^ c := by rw [pow_succ]; ring
  have hzR : typeIISharedScaleIndex D z ∈ (R).domain :=
    actualTypeIIRegion_mem_of_root_congruences A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
      _ _ _ _ houter (hC hmem.2.1) hmem.2.2.1 hmem.2.2.2 hleft.1 hleft.2 hright.2
  refine ⟨hzR, ?_⟩
  apply actualTypeIIRegion_scaled_label_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    (f z.2.1) hzR d
  rwa [typeIIShared_scaledRootPairLabelCoefficient]

end
end
end Erdos287.PairPrimeMoment
