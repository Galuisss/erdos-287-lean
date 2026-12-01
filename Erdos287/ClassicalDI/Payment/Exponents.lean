import Erdos287.ClassicalDI.Certificates
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Erdos287.ClassicalDI.Payment

noncomputable section

abbrev dyadicSlack : ℝ := 1 / (10 : ℝ) ^ 10

structure TypeIRegion (θ ξ ρ m : ℝ) : Prop extends Block θ ξ where
  m_lower : σ θ ξ - dyadicSlack ≤ m
  rho_lower : ξ - (σ θ ξ - 3 * θ - τ) - dyadicSlack ≤ ρ
  rho_upper : ρ ≤ b - (σ θ ξ - 3 * θ - τ) + dyadicSlack

structure TypeIIRegion (θ ξ ν ρ : ℝ) : Prop extends Block θ ξ where
  nu_lower : 1 - 3 * σ θ ξ - dyadicSlack ≤ ν
  nu_upper : ν ≤ 1 / 4 + dyadicSlack
  rho_lower : ξ - ν + τ - dyadicSlack ≤ ρ
  rho_upper : ρ ≤ b - ν + τ + dyadicSlack

def typeIExponents (θ ξ ρ m : ℝ) : Fin 5 → ℝ := ![
  (3 * θ + (ξ - ρ) - m) / 2,
  (4 * θ + 4 * ρ + 2 * (ξ - ρ) - 2) / 4,
  (5 * θ + 4 * ρ + (ξ - ρ) - 1 - m) / 4,
  (4 * θ + 3 * ρ + 2 * (ξ - ρ) - 1 - m) / 4,
  (5 * θ + 2 * ρ + (ξ - ρ) - 3 * m) / 4]

theorem typeI_exponents {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) (i : Fin 5) :
    typeIExponents θ ξ ρ m i ≤ -(3 * τ / 8) := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm, hρ0, hρ1⟩
  fin_cases i <;>
    dsimp [typeIExponents, σ, δ, τ, b, dyadicSlack] at * <;> linarith

def typeIIExponents (θ ξ ν ρ : ℝ) : Fin 6 → ℝ := ![
  3 * θ + ρ - (ξ - ρ) / 2 + ν - 1 / 2,
  5 * θ / 2 + ρ / 2 + 5 * ν / 4 - 1 / 2,
  17 * θ / 8 + 3 * ρ / 4 + ν - 1 / 2,
  (6 * θ + 2 * (ν - (ξ - ρ)) - ν) / 2,
  (5 * θ + (ν - (ξ - ρ)) + ν / 2 - ρ) / 2,
  (17 * θ / 4 + (ν - (ξ - ρ)) - ρ / 2) / 2]

theorem typeII_exponents {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) (i : Fin 6) :
    typeIIExponents θ ξ ν ρ i ≤ -(1 / 20000 : ℝ) := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  fin_cases i <;>
    dsimp [typeIIExponents, σ, δ, τ, b, dyadicSlack] at * <;> linarith

/-- The completion window extends past the ideal first-height transition. -/
theorem typeI_completion_extended {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m)
    (hm : m ≤ θ + ξ + 1 / 100) :
    (ξ - ρ) + m - 1 - θ < -(1 / 10 : ℝ) ∧
      (ξ - ρ) - θ / 2 > 24 / 100 := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm0, hρ0, hρ1⟩
  dsimp [σ, δ, τ, b, dyadicSlack] at *
  constructor <;> linarith

theorem typeI_low_height_exponent {θ ξ m : ℝ} (hm : θ + ξ + 1 / 100 < m) :
    θ + ξ - m < -(1 / 100 : ℝ) := by linarith

end

end Erdos287.ClassicalDI.Payment
