import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalAnnuli
import Erdos287.DivisorPointwise
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
attribute [local irreducible] sieveDimension M26

theorem sharedShortPhysicalCSet_divisor_M26 {N C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hC : 0 ≤ C) (hcap : 8 * C ≤ N ^ (3 : ℕ)) :
    ∀ c ∈ sharedShortPhysicalCSet C, (c.val.divisors.card : ℝ) ≤ N ^ DITail.omega := by
  intro c hc
  exact divisor_card_le_tiny_rpow_M26 hN c.pos (((sharedShortPhysicalCSet_mem hC c).mp hc).2.trans hcap)

end
end Erdos287.PairPrimeMoment
