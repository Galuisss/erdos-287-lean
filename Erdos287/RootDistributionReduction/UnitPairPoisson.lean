import Erdos287.RootDistributionReduction.PeriodicCutoffPoisson
import Erdos287.RootDistributionReduction.UnitPairResidues
import Erdos287.RootDistributionReduction.UnitFibreEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

/-- The original smooth long row for the two literal unit-centered short columns. -/
def unitDoubleCutoffCount (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
    (unitShortColumn V₁ β₁ q₁ c₁ u * star (unitShortColumn V₂ β₂ q₂ c₂ u))

theorem unitDoubleCutoffCount_eq_periodic (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleCutoffCount M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      periodicCutoffCount M (Nat.lcm q₁ q₂)
        (unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) := by
  simp only [unitDoubleCutoffCount, periodicCutoffCount, unitPairResidueWeight_periodic]

def unitDoubleRootFrequency (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
      unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h

theorem unitDoubleCutoffCount_poisson {M : ℝ} (hM : 0 < M)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleCutoffCount M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑' h : ℤ, unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  rw [unitDoubleCutoffCount_eq_periodic, periodicCutoffCount_poisson hM]
  apply tsum_congr
  intro h
  rw [periodicCutoffFrequency, unitPairResidueWeight_phase _ _ _ _ hc₁ hc₂]
  rfl

/-- The finite original long row has the full lcm Kloosterman expansion.
Both principal short frequencies have already vanished. -/
theorem unitDoubleCutoffCount_nonzero_short_poisson {M : ℝ} (hM : 0 < M)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleCutoffCount M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ = ∑' h : ℤ,
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ ∈ (univ : Finset (ZMod q₁)).erase 0,
          ∑ m₂ ∈ (univ : Finset (ZMod q₂)).erase 0,
            unitShortFourierCoefficient V₁ β₁ q₁ m₁ *
              unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
              Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
                (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂))) := by
  rw [unitDoubleCutoffCount_poisson hM _ _ _ _ hc₁ hc₂]
  apply tsum_congr
  intro h
  rw [unitDoubleRootFrequency, unitCompletedRootPair_eq_nonzero_kloosterman]

end

end Erdos287.PairPrimeMoment
