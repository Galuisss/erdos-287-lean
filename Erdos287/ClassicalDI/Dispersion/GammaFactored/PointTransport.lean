import Erdos287.ClassicalDI.Dispersion.GammaFactored.FiniteTransport
import Erdos287.ClassicalDI.Dispersion.GammaFactored.PointKernel

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualUnitPointOnPairs_convolution {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (Q Aux : Finset ℕ) (B m : ℕ)
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support)
    (hQpos : ∀ q ∈ Q, 0 < q) (hQB : ∀ q ∈ Q, q ≤ B) :
    TypeI.actualUnitPointOnPairs A e N hN (f * g) (Q ×ˢ Aux) m =
      unitWFCoprimePoint A e N hN f g (Q ×ˢ Aux) B B m := by
  classical
  unfold TypeI.actualUnitPointOnPairs unitWFCoprimePoint
  simp_rw [sum_product, actualUnitLabelPoint_eq_kernel, unitLabelPoint_eq_kernel]
  simp_rw [← mul_sum]
  exact squarefree_convolution_pair_transport f g Q Aux _ hAux B hQpos hQB
    (fun q aux => rootPointKernel A e N hN q aux m)

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
