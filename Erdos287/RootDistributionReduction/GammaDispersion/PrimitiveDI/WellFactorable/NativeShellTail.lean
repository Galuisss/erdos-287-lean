import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

namespace SharedShortNativeShellData

variable {N : ℝ} (g : SharedShortNativeShellData N)

theorem tail_bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (negativeW : Bool) :
    ‖g.source negativeW - ∑ h ∈ DIPoisson.finiteFrequencies (secondHWindowEnd g.hIndex), g.frequency negativeW h‖ ≤
      N ^ (-80 : ℝ) := by
  have he := sharedShortDIMappedPhysical_rounded_tail_M26 hN g.A g.Ns g.Hs g.K g.Q g.V g.Hcap g.Kt g.ℓ
    g.scale g.leftDiv g.rightMul g.rightMul_pos g.Q_pos g.V_pos g.Kt_pos
    g.A_window g.Ns_window g.Hs_window g.Ns_cap g.Kt_cap g.J g.J_support g.S (zero_lt_one.trans_le g.S_lower)
    g.QH g.KtS g.HS g.QQ g.β g.τ g.x g.y g.a g.a_ne g.β_bound g.K_support g.Js g.W g.Js_support g.W_support
    (typeISecondWindowPNats g.U) (typeISecondWindowPNats g.v) (sharedShortSignedWindow negativeW g.T)
    (typeISecondCompactPNats g.C) g.D g.C g.U g.v g.T g.D_lower g.D_upper (g.C_one hN) g.C_upper
    g.U_lower.le g.U_upper g.v_lower g.v_upper g.T_lower g.T_upper
    (fun u hu ↦ (frequencyWindow_bounds (zero_le_one.trans g.U_lower.le) (mem_subtype.mp hu)).2)
    (fun v hv ↦ (frequencyWindow_bounds (zero_le_one.trans g.v_lower) (mem_subtype.mp hv)).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans g.T_lower)) g.V_cap g.Hcap_upper
  simpa only [source, frequency, B, hIndex, secondHRoundHeight] using he

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
