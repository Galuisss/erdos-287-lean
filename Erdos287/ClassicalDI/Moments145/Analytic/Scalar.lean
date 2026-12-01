import Erdos287.ClassicalDI.KernelData.Coefficients.MellinCoefficients
import Erdos287.BFMCoefficients.MellinCoefficients

namespace Erdos287.ClassicalDI.Moments145.Analytic.Scalar

open KernelData

@[simp] theorem mellinExponential_eq (t s : ℝ) :
    Coefficients.mellinExponential t s = BFMCoefficients.mellinExponential t s := rfl

@[simp] theorem mellinShift_eq (N s : ℝ) :
    Coefficients.mellinShift N s = BFMCoefficients.mellinShift N s := rfl

@[simp] theorem divisorMellinFactor_eq {k : ℕ} (N : ℝ) (d : Fin k → ℕ) (s : Fin k → ℝ) :
    Coefficients.divisorMellinFactor N d s = BFMCoefficients.divisorMellinFactor N d s := rfl

end Erdos287.ClassicalDI.Moments145.Analytic.Scalar
