import Erdos287.ClassicalDI.Moments145.Analytic.Single.MarkedIntegral
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJointHighFrequency
import Erdos287.SinglePrimeMoment.FiniteRestore

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.ClassicalDI.Moments145.Analytic.Single
open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open KernelData.Coefficients ZeroMomentMellin EulerFactors

theorem restore_coefficient_budget (k : ℕ) (hk : 26 ≤ k) :
    10000 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (k ^ 5 + 2 * k ^ 3) ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hk3 : 10000 ≤ k ^ 3 := (by norm_num : 10000 ≤ 26 ^ 3).trans (Nat.pow_le_pow_left hk 3)
  have hpoly : 10000 * k ^ 2 ≤ k ^ 5 := by
    calc
      _ ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_right _ hk3
      _ = _ := by ring
  have hkpow : k ^ 3 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hexp : k ^ 5 + (k ^ 5 + 2 * k ^ 3) ≤ k ^ 6 := by
    have hm := Nat.mul_le_mul_right (k ^ 5) (show 4 ≤ k by omega)
    nlinarith [show k * k ^ 5 = k ^ 6 by ring]
  have ht : 10000 * k ^ 2 * 2 ^ (k ^ 5 + 2 * k ^ 3) ≤ 2 ^ (k ^ 6) := by
    calc
      _ ≤ 2 ^ (k ^ 5) * 2 ^ (k ^ 5 + 2 * k ^ 3) :=
        Nat.mul_le_mul_right _ (hpoly.trans (Nat.lt_two_pow_self.le))
      _ = 2 ^ (k ^ 5 + (k ^ 5 + 2 * k ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
  exact_mod_cast ht

attribute [local irreducible] sieveDimension M0

set_option maxHeartbeats 600000 in
theorem smallJoint_lowFrequency_relative_error_M0 {n D : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hn : 1 ≤ n)
    (hD : 0 < D) (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (s t : Fin sieveDimension → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (ht : ∀ i, |t i| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖(∏' p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) D),
        markedCappedPrimeFactor N (rhoPrimeCutoff N) (e (.inl 0)) (e (.inl 1)) p s t) /
      ((Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) (preSieveModulus (preSieveCutoff sieveDimension) D) : ℂ) *
        frozenPoleModel (preSieveCutoff sieveDimension) D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) - 1‖ ≤
      10000 * (sieveDimension : ℝ) ^ 2 *
        ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
          (1 + Real.log (preSieveCutoff sieveDimension) + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ)) +
          (Real.log N) ^ (-(1 / 3 : ℝ))) := by
  classical
  let k := sieveDimension
  let U := preSieveCutoff k
  let W := preSieveModulus U D
  let y := rhoPrimeCutoff N
  let v := Real.log N
  let θ := v ^ (-(2 / 3 : ℝ))
  let L := 1 + Real.log U + Real.log D
  let E := (U : ℝ)⁻¹ + L * θ + v ^ (-(1 / 3 : ℝ))
  have hNone := one_lt_of_quarter_le hN
  have hv0 : 0 < v := Real.log_pos hNone
  have hv1 : 1 ≤ v := Threshold.one_le_log_of_quarter_le hN
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 26) Threshold.dimension_ge_26)
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hE0 : 0 ≤ E := by
    have hlu := Real.log_natCast_nonneg U
    have hld := Real.log_natCast_nonneg D
    dsimp [E, L]
    positivity
  have hU0 : 0 ≤ (U : ℝ)⁻¹ := by positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hneg : 0 ≤ v ^ (-(1 / 3 : ℝ)) := by positivity
  have hvinv : 0 ≤ v⁻¹ := by positivity
  have hbudget : (2 : ℝ) ^ (k ^ 6) * E ≤
      (1 / 10000000000 : ℝ) / (k : ℝ) ^ (4 * k) := by
    apply le_trans _ (euler_error_budget_with_bad_primes hN hD hDbound)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change E ≤ E + v⁻¹
    exact le_add_of_nonneg_right hvinv
  have heps : (1 / 10000000000 : ℝ) / (k : ℝ) ^ (4 * k) ≤ 1 / 4 := by
    apply (div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < k) _)).mpr
    nlinarith [one_le_pow₀ hkR (n := 4 * k)]
  have hcoeff : 10000 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k ^ 6) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 10000 * (k : ℝ) ^ 2)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (restore_coefficient_budget k Threshold.dimension_ge_26)
  have hsmall : 10000 * (k : ℝ) ^ 2 * E ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hcoeff hE0).trans (hbudget.trans heps)
  obtain ⟨hy2, hylog, hyupper⟩ := rhoPrimeCutoff_bounds_M0 hN
  have hylog0 : 0 ≤ Real.log y := by dsimp [y]; linarith
  have hθy : θ * Real.log y ≤ v ^ (-(1 / 3 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hyupper hθ
    have heq : θ * v ^ (1 / 3 : ℝ) = v ^ (-(1 / 3 : ℝ)) := by
      dsimp [θ]
      rw [← Real.rpow_add hv0]
      congr 1
      ring
    exact hh.trans_eq heq
  have hz : ‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ ≤ 2 * θ := norm_mellinShift_low_frequency hNone hv1 (hs _)
  have hw : ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖ ≤ 2 * θ := norm_mellinShift_low_frequency hNone hv1 (ht _)
  have hfreeze : 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ + ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤
      64 * v ^ (-(1 / 3 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right (show 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ +
      ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) ≤ 64 * θ by linarith) hylog0
    nlinarith
  have ha : 100 * (k : ℝ) ^ 2 / U ≤ 1 / 4 := by
    rw [div_eq_mul_inv]
    apply le_trans _ hsmall
    have hEU : (U : ℝ)⁻¹ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    nlinarith [mul_le_mul_of_nonneg_left hEU (by positivity : 0 ≤ (k : ℝ) ^ 2)]
  have hfsmall : 16 * (‖BFMCoefficients.mellinShift N (s (e (.inl 1)))‖ + ‖BFMCoefficients.mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤ 1 := by
    apply hfreeze.trans
    have hEv : v ^ (-(1 / 3 : ℝ)) ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    have hh := mul_le_mul_of_nonneg_left hEv (by norm_num : (0 : ℝ) ≤ 64)
    nlinarith
  have hW : 0 < W := preSieveModulus_pos _ _
  have hpprime : ∀ p ∈ smallPrimeSet W y, p.Prime := fun p hp ↦ ((mem_smallPrimeSet hW).mp hp).1
  have hPlarge : ∀ p ∈ smallPrimeSet W y, U < p := by
    intro p hp
    have hm := (mem_smallPrimeSet hW).mp hp
    exact preSieveOutsidePrime_large ⟨p, hm.1, hm.2.2⟩
  have hrestore := finiteRestore_relative_error e hn (hundred_mul_sq_le_cutoff k Threshold.dimension_ge_26)
    (smallPrimeSet W y) Finset.sdiff_subset hPlarge (by dsimp [y]; linarith) hNone s t ha hfsmall
  rw [finiteFrozenProduct_smallPrimeSet] at hrestore
  have hfull := Single.low_frequency_totientEuler_relative_error_M0 hn (Single.retained_dimension_le e) hD hDbound hN
    (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r))) (fun r ↦ hs _) (fun r ↦ ht _)
  have hfull' : ‖(∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
      frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r))) - 1‖ ≤
      1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ + L * θ) := by
    convert hfull using 1
    congr 3
    apply tprod_congr
    intro p
    exact twoMarkedPrimeFactor_eq_localFactor p.property.1 N e s t
  have hfullsmall : 1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ + L * θ) ≤ 1 := by
    have hEfull : (U : ℝ)⁻¹ + L * θ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
    have hh := mul_le_mul_of_nonneg_left hEfull (by positivity : 0 ≤ (k : ℝ) ^ 2)
    nlinarith
  have hcap := cappedEulerProduct_restore hW e hNone s t hrestore.1
  change _ ≤ 10000 * (k : ℝ) ^ 2 * E
  change (∏' p : OutsidePrime W, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) = _ at hcap
  rw [hcap]
  have hprod : (((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) *
      (∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
      ((Mertens.preSievedPrimeProduct y W : ℂ) * frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) =
      (((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
        (Mertens.preSievedPrimeProduct y W : ℂ)) *
      ((∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
        frozenPoleModel U D N (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))) := by ring
  rw [hprod]
  apply (near_one_product_error hrestore.2 hfull' hfullsmall).trans
  rw [div_eq_mul_inv]
  have hEU : (U : ℝ)⁻¹ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hEv : v ^ (-(1 / 3 : ℝ)) ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hEL : (U : ℝ)⁻¹ + L * θ ≤ E := by dsimp [E]; linarith [mul_nonneg hL0 hθ]
  have hhU := mul_le_mul_of_nonneg_left hEU (by positivity : 0 ≤ (k : ℝ) ^ 2)
  have hhL := mul_le_mul_of_nonneg_left hEL (by positivity : 0 ≤ (k : ℝ) ^ 2)
  have hvk : v ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ 2 * E :=
    hEv.trans (le_mul_of_one_le_left hE0 hk2)
  nlinarith only [hfreeze, hhU, hhL, hvk, hE0, mul_nonneg (sq_nonneg (k : ℝ)) hE0]

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
