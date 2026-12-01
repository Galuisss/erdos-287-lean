module

public import Erdos287.SpectralGap.NormalizedCuspEnergy
public import Erdos287.SpectralGap.PeriodicCuspTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

/-- The exact all-cusp constant-term condition on an actual smooth surface vector. -/
def IsAllCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) : Prop :=
  ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y → heightFourierCoefficient (modularCuspChart hN F g) 0 y = 0

/-- A uniform energy tail at every genuine cusp, using the concrete common width-one coordinates. -/
theorem all_cusp_tail_le_energy {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hCusp : IsAllCuspidal hN F) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖modularCuspChart hN F g z‖ ^ 2) ≤
      (1 / b ^ 2) * ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨hMass, _⟩ := normalized_cusp_square_mass_bound hN F g hb
  obtain ⟨hEnergy, hEnergyBound⟩ := normalized_cusp_energy_bound hN F hE g hb
  have ht := periodic_cusp_tail_le_energy (modularCuspChart_coordinateSmooth hN F g)
    (modularCuspChart_periodic hN F g) hb hMass hEnergy
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
        exact hCusp g y (hb.trans_le hy))
  exact ht.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hEnergyBound (show 0 ≤ 1 / b ^ 2 by positivity))

end

end Erdos287.SpectralGap
