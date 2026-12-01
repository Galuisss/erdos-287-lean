import Erdos287.RootDistributionReduction.GammaDispersion.RootMass
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSums

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Aux T : Finset ℕ)

theorem actualDensityRoot_totient_sum (f : ArithmeticFunction ℂ) :
    (∑ i : ActualDensityRoot A e N Aux T 1,
      ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) =
      ∑ r ∈ T, ∑ aux ∈ Aux, actualRootDensityMass A e N hN f r aux := by
  rw [Fintype.sum_sigma]
  have he (d : ActualDensityLabel A e N Aux T 1) :
      (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
        ‖actualDensityWeight hN f ⟨d, a⟩‖ / (actualDensityModulus ⟨d, a⟩).totient) =
        actualRootDensityMass A e N hN f d.val.2 d.val.1 := by
    have hd := actualDensityLabel_good d
    unfold actualRootDensityMass
    rw [dite_eq_left hd]
    simp only [actualDensityWeight, actualDensityModulus, mul_one]
    rw [← sum_div]
    congr 1
    exact (finset_sum_eq_subtype_sum (retainedAuxiliaryRoots A e d.val.1) (fun a : ℕ ↦
      ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f d.val.1 d.val.2 hd.2.1 a‖)).symm
  simp_rw [he]
  rw [← finset_sum_eq_subtype_sum (actualDensityLabels A e N Aux T 1)
    (fun p : ℕ × ℕ ↦ actualRootDensityMass A e N hN f p.2 p.1)]
  unfold actualDensityLabels
  rw [sum_filter]
  have hbad (p : ℕ × ℕ) :
      (if actualPoissonLabelGood A e N 1 p.1 p.2 then actualRootDensityMass A e N hN f p.2 p.1 else 0) =
        actualRootDensityMass A e N hN f p.2 p.1 := by
    split_ifs with hp
    · rfl
    · simp only [actualRootDensityMass, dite_eq_right hp]
  simp_rw [hbad]
  rw [sum_product, sum_comm]

theorem actualDensityRoot_totient_sum_M26 {H : ℕ} (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hH : H + 1 ≤ 3000000000000000000)
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hT : T ⊆ typeIWFCarrier N) :
    (∑ i : ActualDensityRoot A e N Aux T 1,
      ‖actualDensityWeight hN f i‖ / (actualDensityModulus i).totient) ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  rw [actualDensityRoot_totient_sum A e hN Aux T f]
  calc
    _ ≤ ∑ r ∈ typeIWFCarrier N, ∑ aux ∈ Aux, actualRootDensityMass A e N hN f r aux :=
      sum_le_sum_of_subset_of_nonneg hT (fun r _ _ ↦ sum_nonneg fun aux ha ↦
        actualRootDensityMass_nonneg A e N hN f r aux)
    _ ≤ ∑ r ∈ typeIWFCarrier N, ∑ aux ∈ retainedLabelCarrier
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        actualRootDensityMass A e N hN f r aux := by
      apply sum_le_sum
      intro r hr
      exact sum_le_sum_of_subset_of_nonneg hAux (fun aux _ _ ↦ actualRootDensityMass_nonneg A e N hN f r aux)
    _ ≤ _ := actualRootDensityMass_sum_M26 A e hN f hf hH

end

end Erdos287.PairPrimeMoment
