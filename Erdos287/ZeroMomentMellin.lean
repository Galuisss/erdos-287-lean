import Erdos287.ZeroMomentMellin.Fubini
import Erdos287.ZeroMomentMellin.LocalFactors
import Erdos287.ZeroMomentMellin.EulerProduct
import Erdos287.ZeroMomentMellin.ZetaProduct
import Erdos287.ZeroMomentMellin.MainTerm
import Erdos287.ZeroMomentMellin.FiniteMoment

namespace Erdos287

noncomputable section

open ZeroMomentMellin

attribute [local irreducible] sieveDimension

theorem sieve_zeroMomentMain_eq_integral_tsum (A : IntegerTemplate sieveDimension)
    (U : ℕ) (N : ℝ) (hN : 1 < N) :
    (A.zeroMomentMain U (sieveCoefficients N hN) : ℂ) =
      ∫ z : (Fin sieveDimension → ℝ) × (Fin sieveDimension → ℝ),
        kernelDensityPair sieveDimension sieveKernelH sieveDelta z *
          ∑' x : (Fin sieveDimension → ℕ) × (Fin sieveDimension → ℕ),
            crtDirichletTerm A U N x z.1 z.2 :=
  zeroMomentMain_eq_integral_tsum A U sieveKernelH_pos hN

theorem sieve_zeroMomentMain_eq_eulerProduct_integral (A : IntegerTemplate sieveDimension)
    (U : ℕ) (N : ℝ) (hN : 1 < N) :
    (A.zeroMomentMain U (sieveCoefficients N hN) : ℂ) =
      (preSieveModulus U A.modulus : ℂ)⁻¹ *
        ∫ z : (Fin sieveDimension → ℝ) × (Fin sieveDimension → ℝ),
          kernelDensityPair sieveDimension sieveKernelH sieveDelta z *
            ∏' p : OutsidePrime (preSieveModulus U A.modulus),
              primeDirichletFactor sieveDimension N p z.1 z.2 :=
  zeroMomentMain_eq_eulerProduct_integral A U sieveKernelH_pos hN

end

end Erdos287
