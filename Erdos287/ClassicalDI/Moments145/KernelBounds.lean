import Erdos287.ClassicalDI.KernelData.Bounds
import Erdos287.ClassicalDI.Moments145.KernelParameters

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

abbrev smoothI : ℝ := SieveModel.smoothI
abbrev smoothJ : ℝ := SieveModel.smoothJ
abbrev smoothL : ℝ := SieveModel.smoothL

export KernelData (
  sieve_moment_bounds smoothI_bounds smoothJ_bounds smoothL_bounds
  sieve_retained_fraction_pos sieve_kernel_budget_upper sieve_kernel_budget_lower
  rectangle_J_ratio_specialized rectangle_L_ratio_specialized)

theorem smoothI_pos : 0 < smoothI := KernelData.smoothI_pos

theorem sieveSmooth_J_ratio :
    (1 - kernelRelativeError) * kernelT ≤ (sieveDimension : ℝ) * smoothJ / smoothI :=
  KernelData.sieveSmooth_J_ratio

theorem sieveSmooth_L_ratio :
    smoothL / smoothI ≤
      (1 + kernelRelativeError) * (kernelT / (sieveDimension : ℝ)) ^ 2 :=
  KernelData.sieveSmooth_L_ratio

end

end Erdos287.ClassicalDI.Moments145
