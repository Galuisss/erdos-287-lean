import Erdos287.ZeroMomentMellin.EulerProduct
import Erdos287.ClassicalDI.Moments145.Analytic.Fubini

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

open Erdos287.ZeroMomentMellin

open MeasureTheory Set Filter

/-- The concrete zero-prime BFM main term as its complete Euler-product Mellin integral. -/
theorem zeroMomentMain_eq_eulerProduct_integral {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (A.zeroMomentMain U (KernelData.Coefficients.coefficients k h δ N hh hN) : ℂ) =
      (preSieveModulus U A.modulus : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p z.1 z.2 := by
  rw [zeroMomentMain_eq_integral_tsum A U hh hN]
  simp_rw [crtDirichletTerm_tsum_eulerProduct A U hN]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  ring

end

end Erdos287.ClassicalDI.Moments145.Analytic
