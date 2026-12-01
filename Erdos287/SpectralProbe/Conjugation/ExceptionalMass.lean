import Erdos287.SpectralProbe.Conjugation.Coefficients
import Erdos287.SpectralProbe.ExceptionalRealMean

namespace Erdos287.SpectralProbe.Conjugation

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial
open MaassPoincare.Conjugation
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The true exceptional spectral mass is unchanged by conjugating the negative-frequency data. -/
lemma exceptionalSurfaceMass_negate {N : ℕ} (hN : 0 < N) (U Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Y I a hn0 =
      exceptionalSurfaceMass hN U Y (I.image (fun n => -n)) (fun n => star (a (-n)))
        (negate_nonzero I hn0) := by
  unfold exceptionalSurfaceMass
  simp only [star_star]
  have hv := bandCoefficientVector_conjugate hN U I (fun n => star (a n)) hn0
  simp only [starRingEnd_apply, star_star] at hv
  rw [hv, surfaceSpectralMeasure_conjugate]

/-- Negative-frequency transport of the genuine exceptional level mean. -/
lemma exceptionalRealMean_negate (L U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalRealMean L U Y I a hn0 =
      exceptionalRealMean L U Y (I.image (fun n => -n)) (fun n => star (a (-n)))
        (negate_nonzero I hn0) := by
  unfold exceptionalRealMean
  exact Finset.sum_congr rfl (fun N _ => exceptionalSurfaceMass_negate _ U Y I a hn0)

end

end Erdos287.SpectralProbe.Conjugation
