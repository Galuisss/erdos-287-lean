import Erdos287.ClassicalDI.Dispersion.Canonical
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.ModerateTypeI.BVUnitWindow

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def canonicalPrimeModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (p : ℕ × ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * (modulus A * p.2 * p.1)

theorem canonicalPrimeModulus_dvd {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (p : ℕ × ℕ) :
    p.1 ∣ canonicalPrimeModulus A e p ∧ p.2 ∣ canonicalPrimeModulus A e p := by
  constructor
  · exact dvd_mul_of_dvd_right (dvd_mul_left p.1 _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p.2 _) _) _

theorem canonicalPrimeModulus_pos {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} {p : ℕ × ℕ}
    (h : poissonLabelGood A e N 1 p.2 p.1) : 0 < canonicalPrimeModulus A e p := by
  exact canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero)
    (by simpa only [mul_one] using h.2.2.2.1)

theorem actualCanonicalUnitRootWindow_BV_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ)
    (hq0 : 0 < q) (haux0 : 0 < aux) (hXY : X ≤ Y) :
    |actualCanonicalUnitRootWindow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y| ≤
      N ^ (1 / (10 : ℝ) ^ 18) *
        (2 * (progressionDiscrepancy X (canonicalPrimeModulus A e (q, aux)) +
          progressionDiscrepancy Y (canonicalPrimeModulus A e (q, aux)))) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  letI : NeZero (canonicalPrimeModulus A e (q, aux)) :=
    ⟨(canonical_prime_modulus_pos A preCutoff e haux0 hq0).ne'⟩
  by_cases h : poissonLabelGood A e N 1 aux q
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    let Q := canonicalPrimeModulus A e (q, aux)
    letI : NeZero Q := ⟨(canonicalPrimeModulus_pos A e h).ne'⟩
    rw [actualCanonicalUnitRootWindow, dite_eq_left h]
    unfold canonicalUnitRootWindow
    have hb (a : ℕ) (ha : a ∈ retainedAuxiliaryRoots A e aux) :
        |rootUnitMangoldtWindow Q (canonicalPrimeResidue A preCutoff e aux q a h.2.1
          (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)) X Y| ≤
          2 * (progressionDiscrepancy X Q + progressionDiscrepancy Y Q) := by
      exact rootUnitMangoldtWindow_BV_bound Q _ X Y
        (canonicalPrimeResidue_coprime A preCutoff e aux q a h.2.1
          (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)
          (by simpa only [mul_one] using h.2.2.2.2.2) ha) hXY
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          |retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux a h.2.1| *
          (2 * (progressionDiscrepancy X Q + progressionDiscrepancy Y Q)) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro a ha
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb a ha) (abs_nonneg _)
      _ = (∑ a ∈ retainedAuxiliaryRoots A e aux,
          |retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux a h.2.1|) *
          (2 * (progressionDiscrepancy X Q + progressionDiscrepancy Y Q)) := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (retainedRootCoefficient_l1_bound A preCutoff e hN aux h.1 h.2.1 h.2.2.1)
        (mul_nonneg (by norm_num) (add_nonneg (WeightedBV.progressionDiscrepancy_nonneg _ _)
          (WeightedBV.progressionDiscrepancy_nonneg _ _)))
  · rw [actualCanonicalUnitRootWindow, dite_eq_right h, abs_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (add_nonneg (WeightedBV.progressionDiscrepancy_nonneg _ _)
        (WeightedBV.progressionDiscrepancy_nonneg _ _)))

theorem gammaBV_pair_discrepancy_bound_of_order {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N X d : ℝ} {H : ℕ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNX : N ≤ X)
    (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (f : ArithmeticFunction ℂ) (hH : H + 2 ≤ 3000000000000000000)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < canonicalPrimeModulus A e p ∧
      (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - d)) :
    (∑ p ∈ P, (‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18)) *
      progressionDiscrepancy X (canonicalPrimeModulus A e p)) ≤ X ^ (1 - d / 8) := by
  classical
  have hX := (Threshold.legacy_quarter_le hN).trans hNX
  have hN0 := Threshold.pos_of_quarter_le hN
  have hX0 := pos_of_M26_quarter_le hX
  let Z := ⌊X ^ (1 / 2 - d)⌋₊
  have hmap : ∀ p ∈ P, canonicalPrimeModulus A e p ∈ Icc 1 Z := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1, Nat.le_floor ((hP p hp).2.trans
      (Real.rpow_le_rpow hN0.le hNX (by linarith only [hd'])))⟩
  have hw (p : ℕ × ℕ) (hp : p ∈ P) : ‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18) ≤
      X ^ (1 / (10 : ℝ) ^ 18) * (p.1.divisors.card : ℝ) ^ H := by
    exact (mul_le_mul (hf p.1) (Real.rpow_le_rpow hN0.le hNX (by norm_num))
      (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hm := finite_pair_discrepancy_le_weighted_mean P (canonicalPrimeModulus A e)
    (fun p => ‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18))
    (fun p hp => canonicalPrimeModulus_dvd A e p) (by positivity : 0 ≤ X ^ (1 / (10 : ℝ) ^ 18))
    H hw X Z hmap
  have hb := WeightedBV.divisorWeightedMean_M26 hH
    hX hd hd' Z (Nat.floor_le (by positivity))
  apply hm.trans
  calc
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - d / 4) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - d / 4)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hX).le (by
      dsimp [WeightedBV.bvMargin] at hd
      linarith only [hd])


theorem gammaBV_pair_discrepancy_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N X d : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNX : N ≤ X)
    (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (f : ArithmeticFunction ℂ) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ 6)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < canonicalPrimeModulus A e p ∧
      (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - d)) :
    (∑ p ∈ P, (‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18)) *
      progressionDiscrepancy X (canonicalPrimeModulus A e p)) ≤ X ^ (1 - d / 8) := by
  classical
  have hX := (Threshold.legacy_quarter_le hN).trans hNX
  have hN0 := Threshold.pos_of_quarter_le hN
  have hX0 := pos_of_M26_quarter_le hX
  let Z := ⌊X ^ (1 / 2 - d)⌋₊
  have hmap : ∀ p ∈ P, canonicalPrimeModulus A e p ∈ Icc 1 Z := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1, Nat.le_floor ((hP p hp).2.trans
      (Real.rpow_le_rpow hN0.le hNX (by linarith only [hd'])))⟩
  have hw (p : ℕ × ℕ) (hp : p ∈ P) : ‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18) ≤
      X ^ (1 / (10 : ℝ) ^ 18) * (p.1.divisors.card : ℝ) ^ 6 := by
    exact (mul_le_mul (hf p.1) (Real.rpow_le_rpow hN0.le hNX (by norm_num))
      (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hm := finite_pair_discrepancy_le_weighted_mean P (canonicalPrimeModulus A e)
    (fun p => ‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18))
    (fun p hp => canonicalPrimeModulus_dvd A e p) (by positivity : 0 ≤ X ^ (1 / (10 : ℝ) ^ 18))
    6 hw X Z hmap
  have hb := WeightedBV.divisorWeightedMean_M26 (by norm_num : 6 + 2 ≤ 3000000000000000000)
    hX hd hd' Z (Nat.floor_le (by positivity))
  apply hm.trans
  calc
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - d / 4) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - d / 4)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hX).le (by
      dsimp [WeightedBV.bvMargin] at hd
      linarith only [hd])

end
end Erdos287.ClassicalDI.Dispersion
