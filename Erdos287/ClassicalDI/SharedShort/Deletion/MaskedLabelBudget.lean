import Erdos287.ClassicalDI.SharedShort.Deletion.MaskedTwoScale
import Erdos287.ClassicalDI.SharedShort.Deletion.ActualBoxBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.MaskedLabelBudget

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c d a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
  (hVMd : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2)) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hprodd : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "Rp" => actualTypeIIRegion A e hD N hN (c + 2) a b hS8 hVM hSV hsep hprod hVj
local notation "Rd" => actualTypeIIRegion A e hD N hN d a b hS8 hVMd hSV hsep hprodd hVj
local notation "C" => sieveTypeIILabelCoefficient A e N (Generic.one_lt_of_M26_quarter_le hN)

theorem actualShared_submasked_TT_nonzero_of_label_budgets
    (f : ℕ → ArithmeticFunction ℂ) (S T Q : Finset ℕ)
    (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop)
    (maskRoot : ∀ short, Dispersion.ActualDensityRoot A e N S T short → Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (hmask : ∀ short ∈ Q, ∀ i z m v, maskRoot short i z m v → mask i.1.val z.1.val m v)
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ))
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d)
    (hphysical : (∑ z ∈ (Rp).domain, ∑ t ∈ squarefreeLabelTuples ((Rp).labelValue z),
      if mask (t (false, false), t (false, true)) (t (true, false), t (true, true))
        z.2.2.1 z.2.2.2 then ‖C (f z.2.1) z t‖ * (Rp).indexWeight z else 0) ≤
          (Rp).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8))
    (hdensity : (∑ z ∈ (Rd).domain, ∑ t ∈ squarefreeLabelTuples ((Rd).labelValue z),
      if mask (t (false, false), t (false, true)) (t (true, false), t (true, true))
        z.2.2.1 z.2.2.2 then ‖C (f z.2.1) z t‖ * (Rd).indexWeight z else 0) ≤
          (Rd).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) :
    ‖∑ short ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T short)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN (f short))
        (Ico (2 ^ a) (2 ^ (a + 1))) β
        (maskRoot short) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R h‖ ≤
      14 * K ^ 2 * (2 : ℝ) ^ c *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  have hceil : ⌈5 * (2 : ℝ) ^ c⌉₊ ≤ 2 ^ ((c + 2) + 1) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [show c + 2 + 1 = c + 3 by omega, pow_add]
    norm_num
    nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) c]
  have hp16 : 16 ≤ (Rp).exponent := by change 16 ≤ rootControlExponent; norm_num [rootControlExponent]
  have hd16 : 16 ≤ (Rd).exponent := by change 16 ≤ rootControlExponent; norm_num [rootControlExponent]
  have hβp : ∀ z ∈ (Rp).domain,
      ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K ^ 2 * (Rp).indexWeight z := by
    intro z hz
    exact typeIIShared_short_coefficient_pair_weight (Rp) hz hp16 β hK hβ
  have hβd : ∀ z ∈ (Rd).domain,
      ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K ^ 2 * (Rd).indexWeight z := by
    intro z hz
    exact typeIIShared_short_coefficient_pair_weight (Rd) hz hd16 β hK hβ
  have hp := actualShared_box_mask_count_le A e hD N hN (c + 2) a b hS8 hVM hSV hsep hprod hVj
    f S T Q hQ hceil mask β (sq_nonneg K) hβp hphysical
  have hd := actualShared_box_mask_count_le A e hD N hN d a b hS8 hVMd hSV hsep hprodd hVj
    f S T Q hQ (show 2 ^ d ≤ 2 ^ (d + 1) from Nat.pow_le_pow_right (by decide) (Nat.le_succ d))
      mask β (sq_nonneg K) hβd hdensity
  apply actualShared_submasked_TT_nonzero_two_scale P hN f Q mask maskRoot hmask rPhi r
    (show 0 < (2 : ℝ) ^ c by positivity) hw L R (Ico (2 ^ a) (2 ^ (a + 1))) β
    (fun v hv => (Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1)
    (2 ^ d) (Nat.two_pow_pos d) hU (K ^ 2)
  · apply hp.trans_eq
    change K ^ 2 * (((A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2)) *
      ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b * Real.exp _) = _
    rw [pow_add]
    norm_num
    ring
  · apply hd.trans_eq
    change K ^ 2 * (((A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d) *
      ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b * Real.exp _) = _
    push_cast
    ring

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
