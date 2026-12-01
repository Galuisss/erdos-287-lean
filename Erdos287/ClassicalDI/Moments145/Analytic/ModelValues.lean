import Erdos287.ClassicalDI.Moments145.Analytic.Model.Reindex
import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.SieveModelIntegral.MarkedCoordinates

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

open MeasureTheory Filter Erdos287.SieveModelIntegral Erdos287.KernelIntegrals
open KernelData.Coefficients KernelData.Integrals Model

attribute [local irreducible] sieveDimension M0

theorem physicalKernel_mass :
    (∫ u : Fin sieveDimension → ℝ, KernelData.Integrals.physicalKernel sieveDimension KernelData.kernelH δ u ^ 2
      ∂Model.positiveOrthantMeasure (Fin sieveDimension)) = KernelData.smoothI := by
  rw [Model.physicalKernel_mass_eq_scaled_smoothI KernelData.kernelH_pos δ]
  exact (Model.scaledSmoothMoment_zero sieveDimension δ).symm

theorem mellinModel_integral_actual :
    (∫ st, Model.mellinModel sieveDimension KernelData.kernelH δ st) = (KernelData.smoothI : ℂ) := by
  rw [Model.mellinModel_integral sieveDimension KernelData.kernelH_pos δ]
  calc
    _ = ∫ u : Fin sieveDimension → ℝ,
        Complex.ofRealLI (KernelData.Integrals.physicalKernel sieveDimension KernelData.kernelH δ u ^ 2)
          ∂Model.positiveOrthantMeasure (Fin sieveDimension) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      change (KernelData.Integrals.physicalKernel sieveDimension KernelData.kernelH δ u : ℂ) ^ 2 =
        ((KernelData.Integrals.physicalKernel sieveDimension KernelData.kernelH δ u ^ 2 : ℝ) : ℂ)
      norm_cast
    _ = Complex.ofRealLI (∫ u : Fin sieveDimension → ℝ,
        KernelData.Integrals.physicalKernel sieveDimension KernelData.kernelH δ u ^ 2
          ∂Model.positiveOrthantMeasure (Fin sieveDimension)) := Complex.ofRealLI.integral_comp_comm _
    _ = _ := by rw [physicalKernel_mass]; rfl

theorem poleModel_integral_actual {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ sieveDimension *
      (∫ st, Model.poleModel sieveDimension N KernelData.kernelH δ st) = (KernelData.smoothI : ℂ) := by
  rw [← integral_const_mul]
  simp_rw [Model.scaled_poleModel_eq sieveDimension hN]
  exact mellinModel_integral_actual

theorem single_marked_model_integral_actual (i : Fin sieveDimension) {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 1) *
      (∫ st, Model.markedPoleModel (oneMarkedEquiv i) N KernelData.kernelH δ st) = (KernelData.smoothJ : ℂ) :=
  Model.markedPoleModel_integral (oneMarkedEquiv i)
    (by have := sieveDimension_ge_145; omega) (by norm_num [δ]) hN

theorem pair_marked_model_integral_actual (i j : Fin sieveDimension) (hij : i ≠ j)
    {N : ℝ} (hN : 1 < N) :
    (Real.log N : ℂ) ^ (sieveDimension - 2) *
      (∫ st, Model.markedPoleModel (twoMarkedEquiv i j hij) N KernelData.kernelH δ st) = (KernelData.smoothL : ℂ) :=
  Model.markedPoleModel_integral (twoMarkedEquiv i j hij)
    (by have := sieveDimension_ge_145; omega) (by norm_num [δ]) hN


end

end Erdos287.ClassicalDI.Moments145.Analytic
