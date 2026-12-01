import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.ActualCount
import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.BoxBudget

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
attribute [local irreducible] Dispersion.actualDensityLabels retainedAuxiliaryRoots
  Dispersion.actualDensityModulus Dispersion.actualDensityResidue SharedShort.actualPairCarrierRootWeight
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

local notation "Rp" => Deletion.actualTypeIIRegion A e hD N hN (c + 2) a b hS8 hVM hSV hsep hprod hVj
local notation "Rd" => Deletion.actualTypeIIRegion A e hD N hN d a b hS8 hVMd hSV hsep hprodd hVj
local notation "C" => Deletion.sieveTypeIILabelCoefficient A e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)

include hD hS8 hVM hVMd hSV hsep hprod hprodd hVj

theorem actualShared_weighted_short_gcd_TT_nonzero_M26
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (κ : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (hκ : ∀ s p q, 0 < p.2 → 0 < q.2 →
      ‖κ s p q‖ ≤ (p.2.divisors.card : ℝ) * q.2.divisors.card)
    {W : ℝ} (hW : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ W)
    (hsupport : ∀ s p q, 0 < p.2 → 0 < q.2 → κ s p q ≠ 0 →
      W < (Nat.gcd s p.2 : ℝ) ∨ W < (Nat.gcd s q.2 : ℝ))
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ))
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s → Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop)
    (hU : ∀ s ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T s,
      SharedShort.actualPairCarrierRootWeight P hN (f s) i ≠ 0 → SharedShort.actualPairCarrierRootWeight P hN (f s) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d) :
    ‖∑ s ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      sharedShortWeightedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN (f s))
        (Ico (2 ^ a) (2 ^ (a + 1))) β (mask s) (fun i z => κ s i.1.val z.1.val)
        rPhi r (show 0 < (2 : ℝ) ^ c by positivity) w L R h‖ ≤
      112 * K ^ 2 * (2 : ℝ) ^ c *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  have hceil : ⌈5 * (2 : ℝ) ^ c⌉₊ ≤ 2 ^ ((c + 2) + 1) := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [show c + 2 + 1 = c + 3 by omega, pow_add]
    norm_num
    nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) c]
  have hp := actualShared_weighted_box_short_gcd_count_M26 A e hD N hN (c + 2) a b
    hS8 hVM hSV hsep hprod hVj f hf S T Q hQ hceil κ hκ hW hsupport β hK hβ
  have hd := actualShared_weighted_box_short_gcd_count_M26 A e hD N hN d a b
    hS8 hVMd hSV hsep hprodd hVj f hf S T Q hQ
    (show 2 ^ d ≤ 2 ^ (d + 1) from Nat.pow_le_pow_right (by decide) (Nat.le_succ d))
      κ hκ hW hsupport β hK hβ
  have hc := actualShared_weighted_shared_TT_nonzero_box_count P hN f Q κ mask rPhi r
    (show 0 < (2 : ℝ) ^ c by positivity) hw L R (Ico (2 ^ a) (2 ^ (a + 1))) β
    (fun v hv => (Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1) (2 ^ d) hU
  apply hc.trans
  calc
    _ ≤ K ^ 2 * (8 * (Rp).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) +
        (10 * (2 : ℝ) ^ c / ((2 ^ d : ℕ) : ℝ)) *
          (K ^ 2 * (8 * (Rd).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8))) :=
      add_le_add hp (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = _ := by
      have hvolp : (Rp).volume = (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2) *
          ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b := rfl
      have hvold : (Rd).volume = (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d *
          ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b := rfl
      rw [hvolp, hvold]
      push_cast
      rw [show (2 : ℝ) ^ (c + 2) = 4 * (2 : ℝ) ^ c by rw [pow_add]; norm_num; ring]
      field_simp [show (2 : ℝ) ^ d ≠ 0 from (pow_pos (by norm_num) d).ne',
        show (2 : ℝ) ^ b ≠ 0 from (pow_pos (by norm_num) b).ne']
      <;> ring

end
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
