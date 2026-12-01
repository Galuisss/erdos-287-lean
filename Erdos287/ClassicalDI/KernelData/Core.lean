import Erdos287.ClassicalDI.KernelData.Parameters
import Erdos287.ClassicalDI.KernelData.Coefficients.Finite
import Erdos287.ClassicalDI.KernelData.Integrals.Bounds

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

attribute [local irreducible] sieveDimension M0

def coefficients (N : ℝ) (hN : 1 < N) : (Fin sieveDimension → ℕ) →₀ ℝ :=
  Coefficients.coefficients sieveDimension kernelH δ N kernelH_pos hN

theorem coefficients_support {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (coefficients N hN).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ :=
  Coefficients.coefficients_support kernelH_pos hN hd

theorem abs_coefficients_le_one (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    |coefficients N hN d| ≤ 1 :=
  Coefficients.abs_coefficient_le_one kernelH_pos hN kernelH_coefficient_budget d


theorem coefficients_squarefree {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (coefficients N hN).support) : ∀ i, Squarefree (d i) :=
  Coefficients.coefficients_squarefree kernelH_pos hN hd

def smoothI : ℝ := Integrals.scaledSmoothMoment sieveDimension δ 0 sieveDimension
def smoothJ : ℝ := Integrals.scaledSmoothMoment sieveDimension δ 1 (sieveDimension - 1)
def smoothL : ℝ := Integrals.scaledSmoothMoment sieveDimension δ 2 (sieveDimension - 2)

end

end Erdos287.ClassicalDI.KernelData
