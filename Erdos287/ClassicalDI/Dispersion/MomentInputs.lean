import Erdos287.ClassicalDI.Dispersion.TailAssembly
import Erdos287.ClassicalDI.Moments145.Analytic.ZeroWindow
import Erdos287.ClassicalDI.Moments145.Analytic.SingleWindow
import Erdos287.ClassicalDI.Moments145.PairMain

namespace Erdos287.ClassicalDI.Dispersion

theorem zeroMomentBudget : ZeroMomentBudget := by
  intro A hD N hN
  exact (Moments145.Analytic.actual_zero_bounds A hD hN).2.2

theorem firstMomentBudget : FirstMomentBudget := by
  intro A hD N hN i
  exact (Moments145.Analytic.actual_single_bounds A hD hN i).2.1

theorem tailStatement_of_pair_inputs
    (hmain : PairMainTermBudget) (hdist : SieveModel.PairRootDistribution) : TailStatement :=
  tailStatement_of_moments_and_distribution zeroMomentBudget firstMomentBudget hmain hdist

theorem tailStatement_of_distribution (hdist : SieveModel.PairRootDistribution) : TailStatement :=
  tailStatement_of_pair_inputs Moments145.PairMain.pairMainTermBudget hdist

end Erdos287.ClassicalDI.Dispersion
