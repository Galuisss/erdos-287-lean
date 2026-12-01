import Erdos287.ClassicalDI.Dispersion.GammaBoxBounds
import Erdos287.ClassicalDI.Dispersion.GammaStretchedPayment
import Erdos287.ClassicalDI.Dispersion.GammaStretchedMass

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

def SpectralGammaBoxBounds : Prop :=
  ∀ {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ), N ≤ L → (R : ℝ) ≤ 40 * N → t ≤ A.primeForm (e (.inl 0)) R →
    ∀ (u : RosserFourierIndex N) (mainBlock auxBlock block : ℕ),
      mainBlock ∈ dyadicSlices (largeGammaCarrier N) →
      auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) →
      block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t) →
      Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
        (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ 4 →
      ∀ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j,
        ‖gammaDyadicUnitHBBox A e N hN (actualRhoFamilyWeight A e N hN L R u)
          (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block j box
            (A.primeForm (e (.inl 0)) L) t‖ ≤
          (if hbBoxTypeI (gammaDyadicSigma auxBlock mainBlock block) block j box then
            (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ (1 - τ / 4)
           else (Erdos287.FactorableUpper.dyadicUpper block : ℝ) *
            Real.exp (-((Real.log (Erdos287.FactorableUpper.dyadicUpper block : ℝ)) ^ (1 / 16 : ℝ)) / 80)) +
            N ^ (1 - typeISmoothingExponent / 8)

theorem gamma_family_cell_stretched_bound (hbox : SpectralGammaBoxBounds) {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (u : RosserFourierIndex N) (mainBlock auxBlock block : ℕ)
    (hmain : mainBlock ∈ dyadicSlices (largeGammaCarrier N))
    (haux : auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support))
    (hb : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)) :
    ‖gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t‖ ≤
      (1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) block) *
        (200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hx := primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hb
  have hxD := primeDyadicUpper_fixed_bound A e hN hRN htt hb
  let x : ℝ := Erdos287.FactorableUpper.dyadicUpper block
  let E := (200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm0 := GammaCount.hbAbsoluteMass_nonneg (Ioc (A.primeForm (e (.inl 0)) L) t) block
  by_cases hregion : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
  · have hrow (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
        (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
        (hactive : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j) :
        ‖gammaDyadicUnitHBBox A e N hN (actualRhoFamilyWeight A e N hN L R u)
          (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block j box
            (A.primeForm (e (.inl 0)) L) t‖ ≤ E := by
      exact (hbox A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block hmain haux hb hregion
        j hj hj4 box hactive).trans (actual_box_errors_le_common_inner
          (hbBoxTypeI (gammaDyadicSigma auxBlock mainBlock block) block j box) hN hx.1 hD1 hxD)
    have hh := gammaCellFour_norm_le A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t hE hrow
    have hp := hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hE)
    simpa only [E, mul_assoc] using hp
  · have hNX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
      hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
    have hYN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
      (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt).trans
        (primeForm_endpoint_bounds A hD hN _ hRN)
    have hh := gammaCellFour_BV_saving A e hD hN hx.1 hx.2
      (actualRhoFamilyWeight A e N hN L R u)
      (by norm_num : 2 * 10 ^ 18 + 13 + 2 ≤ 3000000000000000000)
      (ClassicalDI.FactorableUpper.actualRhoFamilyWeight_norm A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t
      hNX hYN hb hregion
    have hs : N ^ (1 - typeISmoothingExponent / 2) ≤ N ^ (1 - typeISmoothingExponent / 8) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])
    have hsmall : N ^ (1 - typeISmoothingExponent / 8) ≤ E := by
      apply (smoothing_power_le_inner_error hN).trans
      exact mul_le_mul (by nlinarith only [hD1, hN0] : N ≤ 200 * A.modulus * N)
        (typeII_eighty_le_common_inner (Threshold.log_ge_two_pow_thousand hN))
        (Real.exp_nonneg _) (by positivity)
    have hp := (hh.trans (hs.trans hsmall)).trans (le_mul_of_one_le_left hE (le_add_of_nonneg_right hm0))
    simpa only [E, mul_assoc] using hp

end
end Erdos287.ClassicalDI.Dispersion
