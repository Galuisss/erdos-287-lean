import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.ScaledInverse
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Columns

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_column_exponential (m n h : ℕ) (z v : ℝ) :
    typeIISharedExp (-(h : ℝ) * z) * typeIISharedExp (((m : ℝ) - n) * z * v) =
      typeIISharedExp ((m : ℝ) * z * v) *
        Complex.exp (Complex.I * (((-2 * Real.pi * ((h : ℝ) * z + (n : ℝ) * (z * v)) : ℝ)) : ℂ)) := by
  unfold typeIISharedExp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem typeIIShared_fourier_column (β : ℕ → ℂ) (τ z v : ℝ) (m n h : ℕ) :
    (β n * physicalLogPhase τ n) *
        (typeIISharedExp (-(h : ℝ) * z) * typeIISharedExp (((m : ℝ) - n) * z * v)) =
      typeIISharedExp ((m : ℝ) * z * v) * sharedShortFourierColumn β τ z (z * v) n h := by
  rw [typeIIShared_column_exponential, sharedShortFourierColumn]
  ring

theorem typeIIShared_mellin_conjugate (β : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    star (β n) * star (physicalLogPhase (2 * Real.pi * t) n) =
      star (β n) * physicalLogPhase (-2 * Real.pi * t) n := by
  congr 1
  unfold physicalLogPhase
  change (starRingEnd ℂ) (Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

end
end Erdos287.PairPrimeMoment
