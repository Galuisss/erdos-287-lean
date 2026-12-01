import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.StaticMass
import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioElementary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem inverse_totient_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / (a * b).totient ≤ (1 / (a.totient : ℝ)) * (1 / (b.totient : ℝ)) := by
  have hφa : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hφb : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  calc
    _ ≤ 1 / ((a.totient : ℝ) * b.totient) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hφa hφb)
        (by exact_mod_cast Nat.totient_super_multiplicative a b)
    _ = _ := by ring

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ}

theorem actualDensityModulus_dynamic_mul (s : ℕ) (i : ActualDensityRoot A e N Aux T 1)
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2) :
    actualDensityModulus (actualSharedDynamicRoot i hi) = actualDensityModulus i * s := by
  simp only [actualDensityModulus, actualSharedDynamicRoot, mul_one, mul_assoc]

theorem sum_actualDensityRoot_static_add {γ : Type*} [AddCommMonoid γ] (s : ℕ)
    (F : ActualDensityRoot A e N Aux T s → γ) :
    (∑ i, F i) = ∑ i : ActualDensityRoot A e N Aux T 1,
      if hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 then F (actualSharedDynamicRoot i hi) else 0 := by
  calc
    _ = ∑ i : {i : ActualDensityRoot A e N Aux T 1 // actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2},
        F (actualSharedDynamicRoot i.val i.property) := by
      apply Fintype.sum_equiv (actualSharedRootEquiv s)
      intro i
      cases i
      rfl
    _ = _ := finiteSubtype_sum_dite _ _

theorem actualDensityRoot_totient_short_le (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s : ℕ) (hs : 0 < s) :
    (∑ i : ActualDensityRoot A e N Aux T s,
      ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) ≤
      (1 / (s.totient : ℝ)) * ∑ i : ActualDensityRoot A e N Aux T 1,
        ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient := by
  rw [sum_actualDensityRoot_static_add s
    (fun i : ActualDensityRoot A e N Aux T s ↦ ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient),
    mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hg : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2
  · simp only [dite_eq_left hg, actualDensityWeight_dynamic, actualDensityModulus_dynamic_mul]
    calc
      _ = ‖actualDensityWeight hN f i‖ * (1 / ((actualDensityModulus i * s).totient : ℝ)) := by ring
      _ ≤ ‖actualDensityWeight hN f i‖ *
          ((1 / ((actualDensityModulus i).totient : ℝ)) * (1 / (s.totient : ℝ))) :=
        mul_le_mul_of_nonneg_left (inverse_totient_mul_le _ s (NeZero.pos _) hs) (norm_nonneg _)
      _ = _ := by ring
  · simp only [dite_eq_right hg]
    exact mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))

theorem actualDensityRoot_totient_short_M26 {H : ℕ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) (s : ℕ) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ i : ActualDensityRoot A e N Aux T s,
      ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) ≤ N ^ (4 / (10 : ℝ) ^ 18) / s := by
  have hN0 := pos_of_M26_quarter_le hN
  have hφ : (1 : ℝ) / s.totient ≤ N ^ (1 / (10 : ℝ) ^ 18) / s :=
    (inverse_totient_le_divisor_ratio hs).trans (div_le_div_of_nonneg_right
      (divisor_card_le_tiny_rpow_M26 hN hs hsN) (Nat.cast_nonneg s))
  calc
    _ ≤ _ := actualDensityRoot_totient_short_le hN f s hs
    _ ≤ (1 / (s.totient : ℝ)) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left (actualDensityRoot_totient_sum_M26 A e hN Aux T f hf hH hAux hT) (by positivity)
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) / s) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right hφ (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hN0]; congr 2; ring

end

end Erdos287.PairPrimeMoment
