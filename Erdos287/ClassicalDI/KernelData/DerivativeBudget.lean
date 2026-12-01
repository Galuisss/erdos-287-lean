import Erdos287.ClassicalDI.KernelData.Core

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

attribute [local irreducible] sieveDimension M0

theorem derivativeOrder_eq : Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := by
  unfold Integrals.kernelDerivativeOrder actualProfile
  rfl

theorem chi_derivative_budget (j : ℕ) (hj : j ≤ 60 * sieveDimension + 61) (x : ℝ) :
    |iteratedDeriv j Integrals.chi x| ≤
      (4 * ((60 * sieveDimension + 60 : ℕ) : ℝ) + 4) ^ j := by
  have hj' : j ≤ Integrals.kernelDerivativeOrder + 1 := by rw [derivativeOrder_eq]; omega
  simpa only [derivativeOrder_eq] using Integrals.chi_derivative_bound j hj' x

end

end Erdos287.ClassicalDI.KernelData
