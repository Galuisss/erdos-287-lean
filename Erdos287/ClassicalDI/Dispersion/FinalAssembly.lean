import Erdos287.ClassicalDI.Dispersion.MomentInputs
import Erdos287.ClassicalDI.NonSpectral.All

namespace Erdos287.ClassicalDI.Dispersion

theorem tailStatement_of_largeGammaBudget (hΓ : LargeGammaBudget) : TailStatement :=
  tailStatement_of_distribution (NonSpectral.pairRootDistribution_of_largeGammaBudget hΓ)

end Erdos287.ClassicalDI.Dispersion
