import Erdos287.RootDistributionReduction.ModerateTypeI.JointPoisson
import Erdos287.RootDistributionReduction.ModerateTypeI.HBPowerPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def actualTypeIJointHBPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIJointSchwartz r (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := 2 ^ box i) (Nat.two_pow_pos _))
          ((Y : ℝ) * N ^ (-typeISmoothingExponent)) j i.val (2 ^ box i - 1) (2 ^ (box i + 1) - 1)
          (by omega) (hbWindowLower X block) (hbWindowUpper Y block) v) p.1 p.2 v

theorem actualTypeIJointSmooth_eq_hbPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) (hY0 : 0 < Y) :
    actualTypeIJointSmooth A e N hN f S r (typeILongWidth N (2 ^ box i))
      ((Y : ℝ) * N ^ (-typeISmoothingExponent)) (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block) =
        actualTypeIJointHBPoisson A e N hN f S σ block j box i hM r X Y := by
  have hwX : 0 < (Y : ℝ) * N ^ (-typeISmoothingExponent) :=
    mul_pos (by exact_mod_cast hY0) (Real.rpow_pos_of_pos (pos_of_M26_quarter_le hN) _)
  exact actualTypeIJointSmooth_poisson A e N hN f S r
    (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := 2 ^ box i) (Nat.two_pow_pos _)) _ hwX
    Y j i.val (Icc 1 (Y / 2 ^ box i)) (fun v hv ↦ (mem_Icc.mp hv).1) _ _ _ _ _
    (by omega) (min_le_left _ _)

theorem actualGammaUnitHBBoxOnPairs_jointPoisson_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ typeIWFCarrier N ×ˢ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (X Y : ℕ) (hY0 : 0 < Y) (hRN : (R : ℝ) ≤ 10 * N) (hYR : Y ≤ A.primeForm (e (.inl 0)) R)
    (σ : ℝ) (hσ : 1 / 4 ≤ σ) (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R)) (hI : hbBoxTypeI σ block j box) (r : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      ∃ hM : 2 ≤ 2 ^ box i,
        ‖gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box X Y -
          actualTypeIJointHBPoisson A e N hN (gammaLargeCoefficient A e N hN L R) S σ block j box i hM r X Y‖ ≤
          N ^ (1 - typeISmoothingExponent / 2) := by
  classical
  obtain ⟨i, hi, hsel, hb⟩ := actualGammaUnitHBBoxOnPairs_jointSmoothing_M26 A e hD hN L R S hS
    X Y hY0 hRN hYR σ hσ block j hNx hj hj4 box hbox hI r
  have htwo : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num : 1 / (10 : ℝ) ^ 18 ≤ 1 / 4))
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hM : 2 ≤ (2 : ℕ) ^ box i := by
    exact_mod_cast htwo.trans (hb_typeI_selected_scale_lower (one_lt_of_M26_quarter_le hN).le hNx hσ box hI i hsel)
  refine ⟨i, hi, hsel, hM, ?_⟩
  rwa [actualTypeIJointSmooth_eq_hbPoisson A e N hN _ S σ block j box i hM r X Y hY0] at hb

end

end Erdos287.PairPrimeMoment
