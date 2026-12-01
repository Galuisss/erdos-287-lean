import Erdos287.ClassicalDI.Dispersion.GammaBVCell
import Erdos287.ClassicalDI.FactorableUpper.Norm
import Erdos287.ClassicalDI.GammaCount.All

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

/-- The original spectral-region HB boxes, with the genuine smoothing contribution retained. -/
def PowerGammaBoxBounds : Prop :=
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
          (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ (1 - τ / 4) +
            N ^ (1 - typeISmoothingExponent / 8)

theorem gammaCellFour_norm_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block X Y : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (hbox : ∀ j, 1 ≤ j → j ≤ 4 → ∀ box ∈ activeFactorBoxes (Ioc X Y) block j,
      ‖gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y‖ ≤ E) :
    ‖gammaCellFour A e N hN f σ₀ auxBlock mainBlock block X Y‖ ≤
      GammaCount.hbAbsoluteMass (Ioc X Y) block * E := by
  have hj (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
      ‖∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y‖ ≤
      ((activeFactorBoxes (Ioc X Y) block j).card : ℝ) * E := by
    exact (norm_sum_le _ _).trans ((sum_le_sum (hbox j hj hj4)).trans_eq
      (by simp only [sum_const, nsmul_eq_mul]))
  unfold gammaCellFour
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      (by simpa only [norm_mul, Complex.norm_ofNat] using
        mul_le_mul_of_nonneg_left (hj 1 (by omega) (by omega)) (by norm_num : (0 : ℝ) ≤ 4))
      (by simpa only [norm_mul, Complex.norm_ofNat] using
        mul_le_mul_of_nonneg_left (hj 2 (by omega) (by omega)) (by norm_num : (0 : ℝ) ≤ 6))))
    (by simpa only [norm_mul, Complex.norm_ofNat] using
      mul_le_mul_of_nonneg_left (hj 3 (by omega) (by omega)) (by norm_num : (0 : ℝ) ≤ 4))))
    (hj 4 (by omega) (by omega))).trans_eq
  unfold GammaCount.hbAbsoluteMass
  ring

theorem gamma_family_cell_bound (hbox : PowerGammaBoxBounds) {n : ℕ} (A : IntegerTemplate sieveDimension)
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
      ((Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ (1 - τ / 4) +
        N ^ (1 - typeISmoothingExponent / 8)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx := primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hb
  let x : ℝ := Erdos287.FactorableUpper.dyadicUpper block
  let E := x ^ (1 - τ / 4) + N ^ (1 - typeISmoothingExponent / 8)
  have hE : 0 ≤ E := by dsimp [E, x]; positivity
  by_cases hregion : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
  · have hh := gammaCellFour_norm_le A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t hE
      (hbox A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block hmain haux hb hregion)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hE)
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
    have hh' := hh.trans (Real.rpow_le_rpow_of_exponent_le
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
      (by norm_num [typeISmoothingExponent] :
        1 - typeISmoothingExponent / 2 ≤ 1 - typeISmoothingExponent / 8))
    apply hh'.trans
    apply (le_add_of_nonneg_left (show 0 ≤ x ^ (1 - τ / 4) by positivity)).trans
    exact le_mul_of_one_le_left hE (le_add_of_nonneg_right
      (GammaCount.hbAbsoluteMass_nonneg (Ioc (A.primeForm (e (.inl 0)) L) t) block))

end
end Erdos287.ClassicalDI.Dispersion
