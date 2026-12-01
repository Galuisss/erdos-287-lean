import BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Mean

/-! Reduction of genuine progression discrepancies to nonprincipal primitive character means. -/

namespace Erdos287

open BombieriVinogradov.WeightedBombieriVinogradov

theorem progression_discrepancy_le_conductor_mean (Q : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    averageWeightedDiscrepancy X Q ≤
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        Q * Real.log Q * Real.log X / Real.log 2 :=
  averageWeightedDiscrepancy_le_primitiveConductorMean Q hX

end Erdos287
