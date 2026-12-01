import Erdos287.ClassicalDI.Dispersion.GammaBV
import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.ClassicalDI.Dispersion.GammaPayment

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment Erdos287.BombieriVinogradov

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaBV_unit_window_bound_of_order {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N d : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (f : ArithmeticFunction ℂ) (hH : H + 2 ≤ 3000000000000000000)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 ∧ (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - d))
    (X Y : ℕ) (hNX : N ≤ X) (hXY : X ≤ Y) :
    ‖∑ p ∈ P, f p.1 * (actualCanonicalUnitRootWindow A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.1 p.2 X Y : ℂ)‖ ≤
        2 * ((X : ℝ) ^ (1 - d / 8) + (Y : ℝ) ^ (1 - d / 8)) := by
  classical
  have hmod : ∀ p ∈ P, 0 < canonicalPrimeModulus A e p ∧
      (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - d) := by
    intro p hp
    exact ⟨Nat.mul_pos (A.primeSlopes_pos _) (Nat.mul_pos
      (Nat.mul_pos (SieveModel.modulus_pos A) (hP p hp).2.1) (hP p hp).1), (hP p hp).2.2⟩
  have hX := gammaBV_pair_discrepancy_bound_of_order A e hN hNX hd hd' f hH hf P hmod
  have hNY : N ≤ (Y : ℝ) := hNX.trans (by exact_mod_cast hXY : (X : ℝ) ≤ (Y : ℝ))
  have hY := gammaBV_pair_discrepancy_bound_of_order A e hN hNY hd hd' f hH hf P hmod
  calc
    _ ≤ ∑ p ∈ P, ‖f p.1‖ * |actualCanonicalUnitRootWindow A e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.1 p.2 X Y| := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_sum_le P
        (fun p => f p.1 * (actualCanonicalUnitRootWindow A e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.1 p.2 X Y : ℂ))
    _ ≤ ∑ p ∈ P, ‖f p.1‖ * (N ^ (1 / (10 : ℝ) ^ 18) *
        (2 * (progressionDiscrepancy X (canonicalPrimeModulus A e p) +
          progressionDiscrepancy Y (canonicalPrimeModulus A e p)))) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left
        (actualCanonicalUnitRootWindow_BV_bound A e hN p.1 p.2 X Y (hP p hp).1 (hP p hp).2.1 hXY)
        (norm_nonneg _)
    _ = 2 * ((∑ p ∈ P, (‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18)) *
        progressionDiscrepancy X (canonicalPrimeModulus A e p)) +
        ∑ p ∈ P, (‖f p.1‖ * N ^ (1 / (10 : ℝ) ^ 18)) *
          progressionDiscrepancy Y (canonicalPrimeModulus A e p)) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)

theorem gammaBV_unit_window_saving {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hH : H + 2 ≤ 3000000000000000000) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 ∧ (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - τ / 4))
    (X Y : ℕ) (hNX : N ≤ X) (hXY : X ≤ Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖∑ p ∈ P, f p.1 * (actualCanonicalUnitRootWindow A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) p.1 p.2 X Y : ℂ)‖ ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hraw := gammaBV_unit_window_bound_of_order A e hN
    (by norm_num [τ, WeightedBV.bvMargin] : WeightedBV.bvMargin ≤ τ / 4)
    (by norm_num [τ] : τ / 4 ≤ 1 / 1000) f hH hf P hP X Y hNX hXY
  have hpow (Z : ℕ) (hZ : (Z : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      (Z : ℝ) ^ (1 - τ / 4 / 8) ≤ N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8)) := by
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hZ (by norm_num [τ])).trans_eq
      (Real.rpow_mul hN0.le _ _).symm
  have hfour : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (4 : ℝ) ≤ 100).trans (hundred_le_omega_power hN)
  calc
    _ ≤ 2 * (N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8)) +
        N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8))) :=
      hraw.trans (mul_le_mul_of_nonneg_left (add_le_add
        (hpow X ((by exact_mod_cast hXY : (X : ℝ) ≤ Y).trans hYN)) (hpow Y hYN)) (by norm_num))
    _ = 4 * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8)) := by ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8)) :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (1 + 1 / (10 : ℝ) ^ 18) * (1 - τ / 4 / 8)) :=
      (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [τ, typeISmoothingExponent])

end
end Erdos287.ClassicalDI.Dispersion
