import Erdos287.ClassicalDI.Payment.Exponents
import Erdos287.ClassicalDI.IntervalMean.Constants

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Payment

/-- Arithmetic margins for the actual native windows, including the two first heights. -/
theorem typeII_native_margins {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    0 ≤ θ ∧ θ ≤ 1 / 1000 ∧
    1 / 15 < ν ∧ ν < 1 / 3 ∧
    1 / 5 < ρ ∧ ρ < 27 / 50 ∧
    1 / 26 < ξ - ρ ∧ ξ - ρ < 1 / 3 ∧
    τ - dyadicSlack ≤ ν - (ξ - ρ) ∧
    4 * θ - (ξ - ρ) ≤ -(75 / 1000) ∧
    4 * θ + 2 * ρ + ν - 1 ≤ -(16 / 100000) := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  dsimp [σ, δ, τ, b, dyadicSlack] at *
  repeat' constructor
  all_goals linarith

end
end Erdos287.ClassicalDI.SharedShort
