import Erdos287.ClassicalDI.NonSpectral.Principal.CarrierBounds
import Erdos287.ClassicalDI.NonSpectral.PrimeWindows
import Erdos287.RootDistributionReduction.PrincipalRootBudget

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SinglePrimeMoment
open Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualCanonicalPrincipalRootWindow_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |Dispersion.actualCanonicalPrincipalRootWindow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y| ≤
      N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · rw [Dispersion.actualCanonicalPrincipalRootWindow, dite_eq_left h]
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)
    have hQ : 0 < Q := canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) hq
    letI : NeZero Q := ⟨hQ.ne'⟩
    have hsize : (Q : ℝ) ≤ N ^ (11 / 20 : ℝ) := canonical_prime_modulus_le_small_power_M0 A e hD hN h.2.2.1 hqN
    have herr := unitMangoldtWindow_scale_error_M0 A hD hN Q X Y hsize hNX hXY hYN
    have hmass := Dispersion.retainedRootCoefficient_l1_bound A (preSieveCutoff sieveDimension) e hN
      aux h.1 h.2.1 h.2.2.1
    have hdensity := (retainedCanonicalDensity_abs_le A (preSieveCutoff sieveDimension) e
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux q h.2.1
      (Nat.pos_of_ne_zero h.1.ne_zero) hq).trans (div_le_div_of_nonneg_right hmass hφq.le)
    unfold canonicalPrincipalRootWindow
    rw [abs_mul]
    apply (mul_le_mul hdensity herr (abs_nonneg _) (by positivity)).trans_eq
    rw [Real.rpow_add hN0]
    ring
  · rw [Dispersion.actualCanonicalPrincipalRootWindow, dite_eq_right h, abs_zero]
    positivity

theorem canonicalRetainedPrincipalPrefixError_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖Dispersion.canonicalRetainedPrincipalPrefixError A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q X Y‖ ≤
      N ^ (973 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) / q.totient := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hcard := retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
  unfold Dispersion.canonicalRetainedPrincipalPrefixError
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support, N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient := by
      apply sum_le_sum
      intro aux haux
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact actualCanonicalPrincipalRootWindow_bound_M0 A e hD hN q aux X Y hq hqN hNX hXY hYN
    _ = ((retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support).card : ℝ) * (N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (2 * δ) * (N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add hN0]; congr 1; congr 1; ring


theorem actualCanonicalUnitRootWindow_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |Dispersion.actualCanonicalUnitRootWindow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q aux X Y| ≤
      N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · rw [Dispersion.actualCanonicalUnitRootWindow, dite_eq_left h]
    letI : NeZero q := ⟨hq.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) hq).ne'⟩
    have hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one, SieveModel.modulus, SieveModel.preCutoff] using h.2.2.2.2.1
    have hslope : (A.primeSlopes (e (.inl 1))).Coprime q := by simpa only [mul_one] using h.2.2.2.2.2
    have hsize : (Q : ℝ) ≤ N ^ (11 / 20 : ℝ) := canonical_prime_modulus_le_small_power_M0 A e hD hN h.2.2.1 hqN
    have hmass := Dispersion.retainedRootCoefficient_l1_bound A (preSieveCutoff sieveDimension) e hN aux h.1 h.2.1 h.2.2.1
    unfold canonicalUnitRootWindow
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          |retainedRootCoefficient A (preSieveCutoff sieveDimension) e
            (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux a h.2.1| * N ^ (974 / 1000 : ℝ) := by
        apply sum_le_sum
        intro a ha
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (rootUnitMangoldtWindow_bound_M0 A hD hN Q _ X Y
          (canonicalPrimeResidue_coprime A _ e aux q a h.2.1 hmain hslope ha) hsize hNX hXY hYN) (abs_nonneg _)
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (974 / 1000 : ℝ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  · rw [Dispersion.actualCanonicalUnitRootWindow, dite_eq_right h, abs_zero]
    positivity

theorem canonicalRetainedUnitPrefixError_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖Dispersion.canonicalRetainedUnitPrefixError A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q X Y‖ ≤
      N ^ (974 / 1000 + 2 * δ + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hcard := retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
  unfold Dispersion.canonicalRetainedUnitPrefixError
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support, N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro aux haux
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact actualCanonicalUnitRootWindow_bound_M0 A e hD hN q aux X Y hq hqN hNX hXY hYN
    _ = ((retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support).card : ℝ) * N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (2 * δ) * N ^ (974 / 1000 + 1 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring



end
end Erdos287.ClassicalDI.NonSpectral.Principal
