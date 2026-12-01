import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.HBPayment
import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.FixedLoss
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusNormalized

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

theorem actual_mobius_remainder_cutoff_inner_M0
    (x : ℝ) (hNx : N ≤ x) (hx : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (cutoff : ℕ) (hcutoff : shortGcdCutoff x ≤ (cutoff : ℝ))
    {k : ℕ} (hk : k ≤ 7) (HU Hj : ℕ)
    (box : Fin (HeathBrown.factors HU Hj).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU Hj).length))
    (he : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ t, box (he t).val ≤ box (he 0).val)
    (hVupper : (2 : ℝ) ^ a ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ t, (2 : ℝ) ^ box (he t).val) ≤ 2 * (2 : ℝ) ^ a)
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s →
      Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop)
    (hU : ∀ s ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T s,
      SharedShort.actualPairCarrierRootWeight P hN (f s) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f s) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d) :
    ‖∑ s ∈ Q, sharedShortWeightedPairProductNonzeroFamily
      (ι := Dispersion.ActualDensityRoot A e N S T s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue
      (SharedShort.actualPairCarrierRootWeight P hN (f s))
      (Ico (2 ^ a) (2 ^ (a + 1))) (hbRawShortColumn HU Hj a box selection) (mask s)
      (fun i z => sharedShortMobiusRemainder (cutoff * cutoff) s (i.1.val.2 * z.1.val.2))
      rPhi r (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      ((2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hκ : ∀ s (p q : ℕ × ℕ), 0 < p.2 → 0 < q.2 →
      ‖sharedShortMobiusErrorCoefficient cutoff s p.2 q.2‖ ≤
        (p.2.divisors.card : ℝ) * q.2.divisors.card := by
    intro s p q hp hq
    exact sharedShortMobiusErrorCoefficient_norm cutoff s p.2 q.2 hp hq
  have hsupport : ∀ s (p q : ℕ × ℕ), 0 < p.2 → 0 < q.2 →
      sharedShortMobiusErrorCoefficient cutoff s p.2 q.2 ≠ 0 →
      (cutoff : ℝ) < (Nat.gcd s p.2 : ℝ) ∨ (cutoff : ℝ) < (Nat.gcd s q.2 : ℝ) := by
    intro s p q hp hq hne
    rcases sharedShortMobiusErrorCoefficient_support cutoff s p.2 q.2 hp hq hne with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hW : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ (cutoff : ℝ) :=
    (shortGcdCutoff_mono (Deletion.Generic.one_lt_of_M26_quarter_le hN).le hNx).trans hcutoff
  have hh := actualShared_hb_weighted_short_gcd_TT_nonzero_M26 A e hD N hN c d a b
    hS8 hVM hVMd hSV hsep hprod hprodd hVj f hf S T Q hQ
    (fun s p q => sharedShortMobiusErrorCoefficient cutoff s p.2 q.2) hκ hW hsupport
    hk HU Hj box selection he hmax hVupper hprodHB P rPhi r hw L R mask hU
  have hn :
      ‖∑ s ∈ Q, sharedShortWeightedPairProductNonzeroFamily
        (ι := Dispersion.ActualDensityRoot A e N S T s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue
        (SharedShort.actualPairCarrierRootWeight P hN (f s))
        (Ico (2 ^ a) (2 ^ (a + 1))) (hbRawShortColumn HU Hj a box selection) (mask s)
        (fun i z => sharedShortMobiusRemainder (cutoff * cutoff) s (i.1.val.2 * z.1.val.2))
        rPhi r (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ =
      2 * ‖∑ s ∈ Q, ∑' h : ℤ, if h = 0 then 0 else
        sharedShortWeightedPairProductFrequencyFamily
          (ι := Dispersion.ActualDensityRoot A e N S T s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue
          (SharedShort.actualPairCarrierRootWeight P hN (f s))
          (Ico (2 ^ a) (2 ^ (a + 1))) (hbRawShortColumn HU Hj a box selection) (mask s)
          (fun i z => sharedShortMobiusErrorCoefficient cutoff s i.1.val.2 z.1.val.2)
          rPhi r (show 0 < (2 : ℝ) ^ c by positivity) w L R h‖ := by
    simp_rw [sharedShortWeightedPairProductNonzero_remainder,
      sharedShortWeighted_pairProduct_nonzero_family_poisson]
    rw [← mul_sum, norm_mul, Complex.norm_two]
  rw [hn]
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans
  have hcost := remainder_hb_fixed_loss_decay_M0 A hD hN hNx hx (e (.inl 1))
  have hpay := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b by positivity)
  convert hpay using 1 <;> ring


end
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
