import Erdos287.ClassicalDI.TypeI.PointMass
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.StaticMass

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset MeasureTheory PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Aux T : Finset ℕ)

theorem actualDensityRoot_totient_sum (f : ArithmeticFunction ℂ) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux T 1,
      ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient) =
      ∑ r ∈ T, ∑ aux ∈ Aux, TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f r aux := by
  rw [Fintype.sum_sigma]
  have he (d : Dispersion.ActualDensityLabel A e N Aux T 1) :
      (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
        ‖Dispersion.actualDensityWeight hN f ⟨d, a⟩‖ / (Dispersion.actualDensityModulus ⟨d, a⟩).totient) =
        TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f d.val.2 d.val.1 := by
    have hd := Dispersion.actualDensityLabel_good d
    unfold TypeI.actualRootDensityMass
    rw [dite_eq_left hd]
    simp only [Dispersion.actualDensityWeight, Dispersion.actualDensityModulus, TypeI.firstLabelModulus, mul_one]
    rw [← sum_div]
    congr 1
    exact (finset_sum_eq_subtype_sum (retainedAuxiliaryRoots A e d.val.1) (fun a : ℕ ↦
      ‖retainedRootWFWeight A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) f d.val.1 d.val.2 hd.2.1 a‖)).symm
  simp_rw [he]
  rw [← finset_sum_eq_subtype_sum (Dispersion.actualDensityLabels A e N Aux T 1)
    (fun p : ℕ × ℕ ↦ TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f p.2 p.1)]
  unfold Dispersion.actualDensityLabels
  rw [sum_filter]
  have hbad (p : ℕ × ℕ) :
      (if Dispersion.poissonLabelGood A e N 1 p.1 p.2 then TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f p.2 p.1 else 0) =
        TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f p.2 p.1 := by
    split_ifs with hp
    · rfl
    · simp only [TypeI.actualRootDensityMass, dite_eq_right hp]
  simp_rw [hbad]
  rw [sum_product, sum_comm]

theorem actualDensityRoot_totient_sum_M0 {H : ℕ} (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux T 1,
      ‖Dispersion.actualDensityWeight hN f i‖ / (Dispersion.actualDensityModulus i).totient) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  rw [actualDensityRoot_totient_sum A e hN Aux T f]
  calc
    _ ≤ ∑ r ∈ T, ∑ aux ∈ retainedLabelCarrier
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        TypeI.actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f r aux := by
      apply sum_le_sum
      intro r hr
      exact sum_le_sum_of_subset_of_nonneg hAux
        (fun aux _ _ => TypeI.actualRootDensityMass_nonneg A e N _ f r aux)
    _ ≤ _ := TypeI.actualRootDensityMass_sum_M0 A e hN f hf hH T hT

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
