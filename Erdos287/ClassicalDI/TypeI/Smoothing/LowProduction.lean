import Erdos287.ClassicalDI.TypeI.Smoothing.PoissonProduction

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualWFCoprimeHBBox_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hTD : T * S ≤ D ^ 2)
    (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ)) (σ : ℝ) (hσ : 1 / 4 ≤ σ)
    (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) (hY0 : 0 < Y)
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hLow : ∀ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      hbBoxOuterSelection σ block j box = {i} →
      ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
        (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) / (2 ^ box i : ℕ) ≤ N ^ (-(99 / 10000 : ℝ))) :
    ‖actualWFCoprimeHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S
      (dyadicSlice (Ioc X Y) block) (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)‖ ≤
        N ^ (1 - typeISmoothingExponent / 8) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  obtain ⟨i, hi, hsel, hM, hb⟩ := actualWFCoprimeHBBox_to_poisson_M0 A e hD hN f g hf hg P T S D
    hT hS hTS hTD hDD σ hσ block j hNx hj hj4 box hB hBN hbox hI X Y hY0 hY
  have hTS' : (T : ℝ) * S ≤ N ^ (3 : ℕ) := by exact_mod_cast hTS
  have hl := prefixSchwartzPoisson_joint_low_M0 A e hN f g hf hg P T S ⌊N ^ typeISmoothingExponent⌋₊ D
    hT hS hTS' σ block j hj hj4 box hB hBN hbox i hM X Y hY0 hY (hLow i hsel)
  apply ((norm_le_norm_sub_add _ _).trans (add_le_add hb hl)).trans
  have hpow := Real.rpow_le_rpow_of_exponent_le hN1
    (by norm_num [typeISmoothingExponent] : (-4 : ℝ) ≤ 1 - typeISmoothingExponent / 6)
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  calc
    _ ≤ 2 * N ^ (1 - typeISmoothingExponent / 6) := by linarith only [hpow]
    _ ≤ N ^ DITail.omega * N ^ (1 - typeISmoothingExponent / 6) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega, typeISmoothingExponent])

end
end Erdos287.ClassicalDI.TypeI
