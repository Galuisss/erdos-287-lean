import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellGeometry
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedEnergyM26

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26

theorem sharedShort_window_pnats_card {U : ℝ} (hU : 0 ≤ U) :
    ((typeISecondWindowPNats U).card : ℝ) ≤ 2 * U := by
  have hc : (typeISecondWindowPNats U).card ≤ (frequencyWindow U).card := by
    apply card_le_card_of_injOn (fun u : ℕ+ ↦ (u : ℕ))
    · intro u hu
      exact mem_subtype.mp hu
    · intro u hu v hv he
      exact PNat.coe_injective he
  exact (Nat.cast_le.mpr hc).trans (frequencyWindow_card hU)

namespace SharedShortNativeShellData

variable {N : ℝ} (g : SharedShortNativeShellData N)

theorem mass_bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (negativeW : Bool) :
    DITail.coefficientMass (typeISecondWindowPNats g.U) (typeISecondWindowPNats g.v)
      (sharedShortSignedWindow negativeW g.T) (fun u v w ↦ g.B u v w) ≤
      N ^ (10 * DITail.omega) * ((g.V : ℝ) ^ 2 * g.Hcap ^ 2 / (g.Q : ℝ) ^ 2) := by
  have he := sharedShortDIMappedPhysicalB_coefficientMass_M26 hN g.A g.Ns g.Hs g.K g.Q g.V g.Hcap g.Kt g.ℓ
    g.Q_pos g.V_pos g.Kt_pos g.A_window g.Ns_window g.Hs_window g.Ns_cap g.Kt_cap g.J g.J_support
    g.S (zero_lt_one.trans_le g.S_lower) g.QH g.KtS g.HS g.QQ g.β g.τ g.x g.y g.a g.a_ne g.β_bound g.K_support
    g.Js g.W g.Js_support g.W_support g.scale g.leftDiv g.rightMul g.rightMul_pos
    (typeISecondWindowPNats g.U) (typeISecondWindowPNats g.v) (sharedShortSignedWindow negativeW g.T)
  simpa only [B, DITail.omega, mul_one_div] using he

theorem signed_source_bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hgap : ∀ (L : ℕ+) (s : ℝ) (I : Finset ℤ) (hI : ∀ m ∈ I, m ≠ 0), 1 / 4 ≤ s →
      SpectralProbe.SingleExchange.RadialGap L.pos s I hI)
    (negativeH negativeW : Bool) {j : ℕ} (hj : j ∈ range (g.hIndex + 1)) :
    ‖g.signedSource negativeH negativeW j‖ ≤
      N ^ ((8 + 4 * (g.κ : ℝ)) * DITail.omega) * g.mainSize := by
  have he := sharedShortDIMappedPhysical_source_native_bound_M26 hN g.κ
    g.U_lower g.v_lower (zero_lt_one.trans_le g.D_lower) (g.C_pos hN)
    (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le g.T_lower)
    (g.radialY_lower hN hj) rfl hgap negativeH negativeW g.scale g.leftDiv g.rightMul g.rightMul_pos
    g.A g.Ns g.Hs g.K g.Q g.V g.Hcap g.Kt g.ℓ g.Q_pos g.V_pos g.Kt_pos
    g.A_window g.Ns_window g.Hs_window g.Ns_cap g.Kt_cap g.J g.J_support g.S
    (zero_lt_one.trans_le g.S_lower) g.QH g.KtS g.HS g.QQ g.β g.τ g.x g.y g.a g.a_ne g.β_bound g.K_support
    g.Js g.W g.Js_support g.W_support (zero_le_one.trans g.R_lower) g.b_lower g.b_upper
    (g.radialY_upper hN j) (g.UV_cap hN) g.TL g.P₀L g.U_model_lower g.U_model_upper g.v_model_upper g.D_model_upper g.C_model_upper
  simpa only [signedSource, B, mainSize, mul_assoc] using he

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
