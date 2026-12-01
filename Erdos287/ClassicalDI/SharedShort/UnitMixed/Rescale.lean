import Erdos287.ClassicalDI.SharedShort.UnitMixed.StaticMass
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.Rescale

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset MeasureTheory PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ}

theorem actualDensityModulus_dynamic_mul (s : ℕ) (i : Dispersion.ActualDensityRoot A e N Aux T 1)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2) :
    Dispersion.actualDensityModulus (Native.actualSharedDynamicRoot i hi) = Dispersion.actualDensityModulus i * s := by
  simp only [Dispersion.actualDensityModulus, Native.actualSharedDynamicRoot, mul_one, mul_assoc]

theorem sum_actualDensityRoot_static_add {γ : Type*} [AddCommMonoid γ] (s : ℕ)
    (F : Dispersion.ActualDensityRoot A e N Aux T s → γ) :
    (∑ i, F i) = ∑ i : Dispersion.ActualDensityRoot A e N Aux T 1,
      if hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 then F (Native.actualSharedDynamicRoot i hi) else 0 := by
  calc
    _ = ∑ i : {i : Dispersion.ActualDensityRoot A e N Aux T 1 // Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2},
        F (Native.actualSharedDynamicRoot i.val i.property) := by
      apply Fintype.sum_equiv (Native.actualSharedRootEquiv s)
      intro i
      cases i
      rfl
    _ = _ := finiteSubtype_sum_dite _ _

theorem actualDensityRoot_totient_short_le (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s : ℕ) (hs : 0 < s) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux T s,
      ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient) ≤
      (1 / (s.totient : ℝ)) * ∑ i : Dispersion.ActualDensityRoot A e N Aux T 1,
        ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient := by
  rw [sum_actualDensityRoot_static_add s
    (fun i : Dispersion.ActualDensityRoot A e N Aux T s ↦ ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient),
    mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hg : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2
  · simp only [dite_eq_left hg, Native.actualDensityWeight_dynamic, actualDensityModulus_dynamic_mul]
    calc
      _ = ‖Dispersion.actualDensityWeight hN f i‖ * (1 / ((Dispersion.actualDensityModulus i * s).totient : ℝ)) := by ring
      _ ≤ ‖Dispersion.actualDensityWeight hN f i‖ *
          ((1 / ((Dispersion.actualDensityModulus i).totient : ℝ)) * (1 / (s.totient : ℝ))) :=
        mul_le_mul_of_nonneg_left (inverse_totient_mul_le _ s (NeZero.pos _) hs) (norm_nonneg _)
      _ = _ := by ring
  · simp only [dite_eq_right hg]
    exact mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))

theorem actualDensityRoot_totient_short_M0 {H : ℕ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N) (s : ℕ) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux T s,
      ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient) ≤ N ^ (4 / (10 : ℝ) ^ 18) / s := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hφ : (1 : ℝ) / s.totient ≤ N ^ (1 / (10 : ℝ) ^ 18) / s :=
    (inverse_totient_le_divisor_ratio hs).trans (div_le_div_of_nonneg_right
      (divisor_card_le_tiny_rpow_M26 (Threshold.legacy_quarter_le hN) hs hsN) (Nat.cast_nonneg s))
  calc
    _ ≤ _ := actualDensityRoot_totient_short_le hN f s hs
    _ ≤ (1 / (s.totient : ℝ)) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left (actualDensityRoot_totient_sum_M0 A e hN Aux T f hf hH hAux hT) (by positivity)
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) / s) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right hφ (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hN0]; congr 2; ring

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
