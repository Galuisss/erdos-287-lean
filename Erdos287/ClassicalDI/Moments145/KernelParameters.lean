import Erdos287.ClassicalDI.KernelData.Parameters
import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Moments145.Ratio

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

abbrev kernelLambda : ℝ := KernelData.kernelLambda
abbrev kernelT : ℝ := KernelData.kernelT
abbrev kernelH : ℝ := SieveModel.kernelH

export KernelData (
  sieveDimension_cast kernelLambda_eq kernelLambda_gt kernelT_gt_248000
  kernelT_gt kernel_rectangular_loss_lt sieveDimension_ge_kernel_bound kernel_rectangle_correction_lt
  kernel_elementary_error_lt kernel_rectangle_ratio_le kernelH_pos kernelH_inv_lt
  kernelH_coefficient_budget)

end

end Erdos287.ClassicalDI.Moments145
