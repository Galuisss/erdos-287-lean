import Erdos287.ClassicalDI.SharedShort.Deletion.FamilyBudget
import Erdos287.ClassicalDI.SharedShort.Deletion.InnerCutoffs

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

theorem actualRootFamily_inner_bad_stage_M0
    (stage : SharedTTRegion) (hbad : stage ≠ .retained)
    (x : ℝ) (hNx : N ≤ x)
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (mask : ∀ short, Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ))
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d)
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
    (hcrossd : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d) :
    ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β
      (SharedShort.actualRegionMask mask (overlapCutoff x) (shortGcdCutoff x) stage) rPhi r
      (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      14 * K ^ 2 * (2 : ℝ) ^ c *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  rw [SharedShort.actualRootFamily_poisson]
  apply actualShared_bad_submask_TT_nonzero_M26 A e hD N hN c d a b
    hS8 hVM hVMd hSV hsep hprod hprodd hVj stage hbad f hf S T Q hQ
    (W := shortGcdCutoff N) le_rfl
    (SharedShort.actualRegionMask mask (overlapCutoff x) (shortGcdCutoff x) stage) ?_ β hK hβ
    P rPhi r hw L R hU hVlo hcross hcrossd
  intro short hs i z m v hm
  exact badMask_antitone stage
    (overlapCutoff_mono (Generic.one_lt_of_M26_quarter_le hN).le hNx)
    (shortGcdCutoff_mono (Generic.one_lt_of_M26_quarter_le hN).le hNx) _ _ _ _
    (typeIISharedTTRegion_bad hbad hm.2)

theorem actualRootFamily_inner_retained_error_M0
    (x : ℝ) (hNx : N ≤ x)
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    (mask : ∀ short, Dispersion.ActualDensityRoot A e N S T short →
      Dispersion.ActualDensityRoot A e N S T short → ℕ → ℕ → Prop)
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ))
    (P : Finset (ℕ × ℕ)) (rPhi r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ)
    (hU : ∀ short ∈ Q, ∀ i z : Dispersion.ActualDensityRoot A e N S T short,
      SharedShort.actualPairCarrierRootWeight P hN (f short) i ≠ 0 →
      SharedShort.actualPairCarrierRootWeight P hN (f short) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ d)
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ (c + 2))
    (hcrossd : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ d) :
    ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β mask rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R -
      SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β
        (SharedShort.actualRetainedMask mask (overlapCutoff x) (shortGcdCutoff x)) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      84 * K ^ 2 * (2 : ℝ) ^ c *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  let E := 14 * K ^ 2 * (2 : ℝ) ^ c *
    ((A.primeSlopes (e (.inl 1)) : ℝ) * ((2 : ℝ) ^ a) ^ 2 / (2 : ℝ) ^ b *
      Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8))
  have hsplit := SharedShort.actualFamily_retained_error A e N hN P f S T Q
    (Ico (2 ^ a) (2 ^ (a + 1))) β mask (overlapCutoff x) (shortGcdCutoff x) rPhi r
    (show 0 < (2 : ℝ) ^ c by positivity) w L R
  have hsplit' : ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β mask rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R -
      SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β
        (SharedShort.actualRetainedMask mask (overlapCutoff x) (shortGcdCutoff x)) rPhi r
        (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ ≤
      ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained,
        ‖SharedShort.actualRootFamily P hN f Q (Ico (2 ^ a) (2 ^ (a + 1))) β
          (SharedShort.actualRegionMask mask (overlapCutoff x) (shortGcdCutoff x) stage) rPhi r
          (show 0 < (2 : ℝ) ^ c by positivity) w L R‖ := by
    simpa only [SharedShort.actualRootFamily] using hsplit
  apply hsplit'.trans
  calc
    _ ≤ ∑ _stage ∈ (univ : Finset SharedTTRegion).erase .retained, E := by
      apply sum_le_sum
      intro stage hstage
      exact actualRootFamily_inner_bad_stage_M0 A e hD N hN c d a b
        hS8 hVM hVMd hSV hsep hprod hprodd hVj stage (mem_erase.mp hstage).1 x hNx
        f hf S T Q hQ mask β hK hβ P rPhi r hw L R hU hVlo hcross hcrossd
    _ = _ := by
      have hc : ((univ : Finset SharedTTRegion).erase .retained).card = 6 := by decide
      simp only [sum_const, nsmul_eq_mul, hc]
      dsimp only [E]
      ring


end
end Erdos287.ClassicalDI.SharedShort.Deletion
