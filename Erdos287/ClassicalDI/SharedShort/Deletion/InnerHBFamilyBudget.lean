import Erdos287.ClassicalDI.SharedShort.Deletion.InnerFamilyBudget
import Erdos287.ClassicalDI.SharedShort.Deletion.FixedLoss
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawShortBounds

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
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

include hD hS8 hVM hVMd hSV hsep hprod hprodd hVj


theorem actualRootFamily_hb_inner_retained_error_M0
    (x : ℝ) (hNx : N ≤ x) (hx : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (mask : ∀ short, Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    {k : ℕ} (hk : k ≤ 7) (HU Hj : ℕ)
    (box : Fin (HeathBrown.factors HU Hj).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU Hj).length))
    (he : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ t, box (he t).val ≤ box (he 0).val)
    (hVupper : (2 : ℝ) ^ a ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ t, (2 : ℝ) ^ box (he t).val) ≤ 2 * (2 : ℝ) ^ a)
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d)
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
    (hcrossd : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d)
 :
    ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1)))
        (hbRawShortColumn HU Hj a box selection) mask rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R -
      SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1)))
        (hbRawShortColumn HU Hj a box selection)
        (SharedShort.actualRetainedMask mask (overlapCutoff x) (shortGcdCutoff x)) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      ((2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  have hv : 6 ≤ Real.log N := by
    have hh := Generic.log_ge_one_e24_of_quarter hN
    linarith only [hh]
  have hβ : ∀ v, 0 < v → ‖hbRawShortColumn HU Hj a box selection v‖ ≤
      (2 + Real.log N) ^ (8 : ℕ) * (v.divisors.card : ℝ) ^ (8 : ℕ) :=
    fun v hvp => hbRawShortColumn_divisor_envelope hk HU Hj a box selection he hmax hv
      hVupper hprodHB v hvp
  have hh := actualRootFamily_inner_retained_error_M0 A e hD N hN c d a b
    hS8 hVM hVMd hSV hsep hprod hprodd hVj x hNx f hf S T Q hQ mask
    (hbRawShortColumn HU Hj a box selection) (K := (2 + Real.log N) ^ (8 : ℕ))
    (by positivity) hβ P rPhi r hw L R hU hVlo hcross hcrossd
  simp only [← pow_mul, show (8 : ℕ) * 2 = 16 by decide] at hh
  apply hh.trans
  have hcost := hb_fixed_loss_decay_M0 A hD hN hNx hx (e (.inl 1))
  have hpay := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b by positivity)
  convert hpay using 1 <;> ring

theorem actualRootFamily_hb_inner_retained_error_sixteenth_M0
    (x : ℝ) (hNx : N ≤ x) (hx : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (mask : ∀ short, Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    {k : ℕ} (hk : k ≤ 7) (HU Hj : ℕ)
    (box : Fin (HeathBrown.factors HU Hj).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU Hj).length))
    (he : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ t, box (he t).val ≤ box (he 0).val)
    (hVupper : (2 : ℝ) ^ a ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ t, (2 : ℝ) ^ box (he t).val) ≤ 2 * (2 : ℝ) ^ a)
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d)
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
    (hcrossd : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d)
 :
    ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1)))
        (hbRawShortColumn HU Hj a box selection) mask rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R -
      SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1)))
        (hbRawShortColumn HU Hj a box selection)
        (SharedShort.actualRetainedMask mask (overlapCutoff x) (shortGcdCutoff x)) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      ((2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hv : 6 ≤ Real.log N := by
    have hh := Generic.log_ge_one_e24_of_quarter hN
    linarith only [hh]
  have hβ : ∀ v, 0 < v → ‖hbRawShortColumn HU Hj a box selection v‖ ≤
      (2 + Real.log N) ^ (8 : ℕ) * (v.divisors.card : ℝ) ^ (8 : ℕ) :=
    fun v hvp => hbRawShortColumn_divisor_envelope hk HU Hj a box selection he hmax hv
      hVupper hprodHB v hvp
  have hh := actualRootFamily_inner_retained_error_M0 A e hD N hN c d a b
    hS8 hVM hVMd hSV hsep hprod hprodd hVj x hNx f hf S T Q hQ mask
    (hbRawShortColumn HU Hj a box selection) (K := (2 + Real.log N) ^ (8 : ℕ))
    (by positivity) hβ P rPhi r hw L R hU hVlo hcross hcrossd
  simp only [← pow_mul, show (8 : ℕ) * 2 = 16 by decide] at hh
  apply hh.trans
  have hcost := hb_fixed_loss_decay_sixteenth_M0 A hD hN hNx hx (e (.inl 1))
  have hpay := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b by positivity)
  convert hpay using 1 <;> ring

end
end Erdos287.ClassicalDI.SharedShort.Deletion
