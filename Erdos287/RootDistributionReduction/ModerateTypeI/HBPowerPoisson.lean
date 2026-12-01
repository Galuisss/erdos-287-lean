import Erdos287.RootDistributionReduction.ModerateTypeI.HBLongPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem typeILongLower_pos (X block b : ℕ) (hM : 2 ≤ (2 : ℕ) ^ b) (v : ℕ) :
    0 < typeILongLower X block b v := by
  have hh := le_max_right (hbWindowLower X block / v) (2 ^ b - 1)
  unfold typeILongLower
  omega

def actualTypeIHBPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIHBLongSchwartz r (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := 2 ^ box i) (Nat.two_pow_pos _))
          j i.val (typeILongLower X block (box i) v) (typeILongUpper Y block (box i) v)
          (typeILongLower_pos X block (box i) hM v)) p.1 p.2 v

theorem actualTypeILongSmooth_eq_hbPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) :
    actualTypeILongSmooth A e N hN f S r (typeILongWidth N (2 ^ box i))
      (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (typeILongLower X block (box i)) (typeILongUpper Y block (box i)) =
        actualTypeIHBPoisson A e N hN f S σ block j box i hM r X Y := by
  exact actualTypeILongSmooth_poisson A e N hN f S r
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := 2 ^ box i) (Nat.two_pow_pos _)) Y j i.val _ _ _ _
    (typeILongLower_pos X block (box i) hM) (fun v ↦ min_le_left _ _)

theorem actualGammaUnitHBBoxOnPairs_powerPoisson_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (X Y : ℕ) (hRN : (R : ℝ) ≤ 10 * N) (hYR : Y ≤ A.primeForm (e (.inl 0)) R)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y -
          actualTypeIHBPoisson A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box i hM r X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  obtain ⟨i, hi, hsel, hb⟩ := gammaUnitHBBoxOnPairs_powerWidth_M26 A e hD hN
    (gammaLargeCoefficient A e N hN L R) (gammaLargeCoefficient_divisor_bound A e N hN L R)
    S hS R X Y hRN hYR σ hσ block j hNx hj hj4 box hbox hI r
  have htwo : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num : 1 / (10 : ℝ) ^ 18 ≤ 1 / 4))
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hM : 2 ≤ (2 : ℕ) ^ box i := by
    exact_mod_cast htwo.trans (hb_typeI_selected_scale_lower (one_lt_of_M26_quarter_le hN).le hNx hσ box hI i hsel)
  refine ⟨i, hi, hsel, hM, ?_⟩
  rwa [actualTypeILongSmooth_eq_hbPoisson A e N hN _ S σ block j box i hM r X Y] at hb

end

end Erdos287.PairPrimeMoment
