import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.MaskedLabelBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.BadLabelBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 preSieveCutoff sieveMarkedCoefficients
  actualDensityLabels retainedAuxiliaryRoots actualDensityModulus actualDensityResidue actualPairCarrierRootWeight

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c d a b : ℕ)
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
local notation "C" => sieveTypeIILabelCoefficient A e N (one_lt_of_M26_quarter_le hN)

include hD hS8 hVM hVMd hSV hsep hprod hprodd hVj

theorem actualShared_bad_submask_TT_nonzero_M26
    (stage : SharedTTRegion) (hbad : stage ≠ .retained)
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    {W : ℝ} (hW : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ W)
    (maskRoot : ∀ short, ActualDensityRoot A e N S T short → ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (hmask : ∀ short ∈ Q, ∀ i z m v, maskRoot short i z m v →
      typeIISharedTTBadMask stage (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W i.1.val z.1.val m v)
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ))
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : ActualDensityRoot A e N S T short,
      actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (actualDensityModulus i) (actualDensityModulus z) ≤ 2 ^ d)
    (hVlo : N ^ (2 * sieveDelta) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
    (hcrossd : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d)
    :
    ‖∑ short ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N S T short)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f short))
        (Ico (2 ^ a) (2 ^ (a + 1))) β
        (maskRoot short) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R h‖ ≤
      14 * K ^ 2 * (2 : ℝ) ^ c *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  apply actualShared_submasked_TT_nonzero_of_label_budgets A e hD N hN c d a b
    hS8 hVM hVMd hSV hsep hprod hprodd hVj
    f S T Q hQ
    (fun p q m v ↦ typeIISharedTTBadMask stage (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W p q m v)
    maskRoot hmask β hK hβ P rPhi r hw L R hU
  · exact typeIIShared_actual_bad_mask_budget A e hD N hN (c + 2) a b
      hS8 hVM hSV hsep hprod hVj stage hbad f hf hW hVlo hcross
  · exact typeIIShared_actual_bad_mask_budget A e hD N hN d a b
      hS8 hVMd hSV hsep hprodd hVj stage hbad f hf hW hVlo hcrossd

end
end
end Erdos287.PairPrimeMoment
