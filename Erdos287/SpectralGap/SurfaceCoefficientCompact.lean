module

public import Erdos287.SpectralGap.SurfaceCoefficientBudgets
public import Erdos287.SpectralGap.IntervalH1Compact

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

/-- The actual Fourier coefficient restricted to a compact positive-height interval. -/
def heightCoefficientRestriction {N : ℕ} (F : smoothL2Domain N) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) : BoundedContinuousFunction (Icc b B) ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => heightFourierCoefficient F.val n y,
      continuousOn_iff_continuous_restrict.mp (heightCoefficient_interval_continuous F.property.2.1 n hb)⟩

/-- Actual surface height Fourier coefficients of smooth vectors with bounded true mass and
Dirichlet energy. -/
def surfaceHeightCoefficientFamily {N : ℕ} (n : ℤ) {b B : ℝ} (hb : 0 < b) (C D : ℝ) :
    Set (BoundedContinuousFunction (Icc b B) ℂ) :=
  {f | ∃ F : smoothL2Domain N, f = heightCoefficientRestriction F n hb ∧
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ C ∧
    IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
    (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ D}

/-- Every fixed actual surface Fourier coefficient has compact local restrictions on the genuine
surface `H¹` unit ball. -/
theorem isCompact_closure_surfaceHeightCoefficientFamily {N : ℕ} (hN : 0 < N)
    (n : ℤ) {b B C D : ℝ} (hb : 0 < b) (hbB : b < B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IsCompact (closure (surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D)) := by
  let M := 1 + Real.pi / ((N : ℝ) * b)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsub : surfaceHeightCoefficientFamily (N := N) (B := B) n hb C D ⊆
      intervalH1Family b B (B ^ 2 * M * C) (M * D) := by
    rintro f ⟨F, rfl, hmass, hE, henergy⟩
    refine ⟨heightFourierCoefficient F.val n,
      heightFourierCoefficient (verticalDerivative F.val) n,
      heightCoefficient_interval_continuous F.property.2.1 n hb,
      heightCoefficient_interval_continuous F.property.2.1.verticalDerivative n hb,
      (fun y hy => heightFourierCoefficient_hasDerivAt F.property.2.1 n (hb.trans_le hy.1)),
      (fun _ => rfl), ?_, ?_⟩
    · exact (smooth_fourier_height_mass_bound hN F n hb hbB.le).trans
        (mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg _) hM))
    · exact (smooth_fourier_height_derivative_mass_bound hN F hE n hb hbB.le).trans
        (mul_le_mul_of_nonneg_left henergy hM)
  exact (isCompact_closure_intervalH1Family hbB
    (mul_nonneg (mul_nonneg (sq_nonneg _) hM) hC) (mul_nonneg hM hD)).of_isClosed_subset
      isClosed_closure (closure_mono hsub)

end

end Erdos287.SpectralGap
