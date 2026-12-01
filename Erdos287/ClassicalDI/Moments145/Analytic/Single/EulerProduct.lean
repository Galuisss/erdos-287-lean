import Erdos287.SinglePrimeMoment.EulerProduct
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.HighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.Single.Fubini

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Filter KernelData.Coefficients ZeroMomentMellin

theorem singlePrimeMain_eq_eulerProduct_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (singlePrimeMain A U (KernelData.Coefficients.coefficients k h δ N hh hN) i : ℂ) =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), markedPrimeFactor N i p z.1 z.2 := by
  rw [singlePrimeMain_eq_integral_tsum A U i hh hN]
  simp_rw [primeDirichletTerm_tsum_eulerProduct A U i hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  ring


end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
