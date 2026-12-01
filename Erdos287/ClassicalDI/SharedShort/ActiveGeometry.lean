import Erdos287.ClassicalDI.SharedShort.GeometricFamily
import Erdos287.ClassicalDI.SharedShort.Physical
import Erdos287.ClassicalDI.SharedShort.CompletionLevel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedShellModel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DividedModel

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment CorrectedBound
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
set_option maxHeartbeats 900000

theorem active_shell_geometry {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) (G : ℝ) (doubleC negativeW : Bool) (ju jv jw : ℕ)
    (hjw : jw ≤ g.wIndex)
    (hne : (geometricFrozenFamily hx g).shell g.D (g.C doubleC) G
      (secondHWindowScale ju) (secondHWindowScale jv) (secondHWindowScale jw) negativeW ≠ 0) :
    ∃ s : ShellGeometry x ((geometricFrozenFamily hx g).mapped G),
      s.U = secondHWindowScale ju ∧ s.v = secondHWindowScale jv ∧ s.W = secondHWindowScale jw ∧
      s.D = g.D ∧ s.C = g.C doubleC ∧ s.R = g.R ∧ s.b ≤ x ^ (4 * IntervalMean.v) := by
  let U := secondHWindowScale ju
  let v := secondHWindowScale jv
  let T := secondHWindowScale jw
  have hxold := Threshold.legacy_quarter_le hx
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le hxold).le
  have hU1 : 1 ≤ U := secondHWindowScale_one_le ju
  have hv1 : 1 ≤ v := secondHWindowScale_one_le jv
  have hT1 : 1 ≤ T := secondHWindowScale_one_le jw
  have hU0 := zero_le_one.trans hU1
  have hv0 := zero_le_one.trans hv1
  have hV0 : (0 : ℝ) < g.V := by exact_mod_cast g.V_pos hxold
  have hV1 : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos hxold
  have hQ1 : (1 : ℝ) ≤ g.Q := by exact_mod_cast g.Q_pos
  have hS0 : (0 : ℝ) < g.S := by exact_mod_cast g.S_pos
  have hb1 : 1 ≤ g.b := (by norm_num : (1 : ℝ) ≤ 2).trans g.b_bounds.1
  dsimp only [FrozenFamilyData.shell, FrozenFamilyData.mapped, geometricFrozenFamily,
    geometricMappedFamily, MappedFamilyData.withClass, MappedFamilyData.B] at hne
  have hact := sharedShortMappedAuxClass_active_shell g.F g.cl G g.dL g.dR g.F_pos g.overlap_pos
    g.aux_left_pos g.aux_right_pos g.aux_left_dvd g.dL_pos g.dR_pos g.Qs g.K g.Kt g.ℓ
    g.Q g.V g.Q_pos (g.V_eight hxold) g.Qs_window (fun k hk => (mem_Icc.mp hk).1)
    g.Ns g.Hs g.J g.β g.τ g.x g.y g.a g.Js (g.W.erase 0)
    (sharedShortSignedWindow negativeW T) (typeISecondCompactPNats (g.C doubleC)) _ _
    g.D (g.C doubleC) U v hU0 hv0 hne
  have hm := sharedShortMappedAuxClass_active_model g.F g.cl G g.dL g.dR g.F_pos g.overlap_pos
    g.aux_left_pos g.aux_right_pos g.aux_left_dvd g.dL_pos g.dR_pos g.Qs g.K g.Kt g.ℓ
    g.Q g.V g.Q_pos (g.V_pos hxold) g.Qs_window (fun k hk => mem_Icc.mp hk)
    g.Ns g.Hs g.J g.β g.τ g.x g.y g.a g.Js (g.W.erase 0)
    (sharedShortSignedWindow negativeW T) (typeISecondCompactPNats (g.C doubleC)) _ _
    g.D (g.C doubleC) U v hU0 hv0 hne
  have hUl : (g.Q : ℝ) * (g.V : ℝ) ^ 2 ≤ g.b * U :=
    hm.1.trans (mul_le_mul_of_nonneg_right g.b_bounds.1 hU0)
  have hUu : U ≤ g.b * g.Q * (g.V : ℝ) ^ 2 := hm.2.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.b_bounds.2.1 (Nat.cast_nonneg g.Q)) (sq_nonneg (g.V : ℝ)))
  have hvu : v ≤ g.b * g.Q := hm.2.2.trans
    (mul_le_mul_of_nonneg_right g.b_bounds.2.2.1 (Nat.cast_nonneg g.Q))
  have hdc := sharedShort_divided_physical_model (g.R_pos hxold) hV0 g.cl.mainLeft g.cl.mainRight
    g.main_left_pos g.main_right_pos hb1 g.b_bounds.2.2.2.1 g.b_bounds.2.2.2.2 doubleC
  have hupper := sharedShort_native_model_upper hx1 (zero_le_one.trans hb1) (g.b_coarse hxold)
    (Nat.cast_nonneg g.Q) g.Q_upper (Nat.cast_nonneg g.V) g.V_upper (g.R_pos hxold).le g.R_upper
    hUu hv0 hvu hdc.2.1 hdc.2.2.2
  have hlower := sharedShort_native_model_lower hx1 (zero_lt_one.trans_le hb1) (g.b_coarse hxold)
    hV1 g.R_lower hdc.1 hdc.2.2.1
  have hD0 : 0 < g.D := zero_lt_one.trans_le hlower.1
  have hC1 : 1 ≤ g.C doubleC :=
    (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans hlower.2
  have hP0 := sharedShort_native_model_profile hx1
    (((by norm_num : (2 : ℝ) ≤ 32).trans (SharedShortFrozenFamilyData.fixed_small hxold)).trans (SharedShortFrozenFamilyData.omega_small hxold))
    hb1 (g.b_coarse hxold) hQ1 g.V_lower (g.R_pos hxold) hv0 hD0 hUl hdc.2.2.2 hdc.1
  change 2 * v * g.C doubleC / g.D ≤ U * v at hP0
  have hCDU : g.C doubleC ≤ g.D * U := by
    have hh : (2 * g.C doubleC / g.D) * v ≤ U * v := by convert hP0 using 1 <;> ring
    have hc := (div_le_iff₀ hD0).mp ((mul_le_mul_iff_left₀ (zero_lt_one.trans_le hv1)).mp hh)
    nlinarith only [hc, (zero_le_one.trans hC1)]
  have hTtop := sharedShort_uniform_frequency_round_bound g.a g.Kt g.V g.Y g.a_ne g.Kt_pos
    (g.V_pos hxold) g.Y_pos hS0 g.KtS g.a_abs jw hjw
  have hcoarse : (g.F : ℝ) * g.Q * (g.V : ℝ) ^ 2 / 32 ≤ U * v := by
    have hp : 0 ≤ (g.F : ℝ) * g.Q * (g.V : ℝ) ^ 2 := by positivity
    linarith only [hact.2.1, hp]
  have hTL := sharedShort_native_transport_window hQ1 hV0 hS0 (Nat.cast_nonneg g.Y)
    (by exact_mod_cast g.F_pos) g.strong hcoarse hact.2.2 hTtop
  have hHC := completion_height_le_model hx hb1 (g.b_coarse hxold) hQ1 g.V_lower
    (g.R_pos hxold) hv1 hD0 (zero_le_one.trans hC1) hUl hdc.2.2.2 hdc.1
  have hx3 : x ≤ x ^ (3 : ℕ) := le_self_pow₀ hx1 (by decide)
  have h4 : (4 : ℝ) ≤ x ^ (2 : ℕ) :=
    ((by norm_num : (4 : ℝ) ≤ 100000).trans (inner_scale_ge_100000 hx)).trans
      (le_self_pow₀ hx1 (by decide))
  have hlevel : 4 * (U * v) ≤ x ^ (3 : ℕ) := by
    calc
      _ ≤ 4 * x := mul_le_mul_of_nonneg_left hupper.2.2.2.2 (by norm_num)
      _ ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right h4 hx0.le
      _ = _ := by ring
  let s : ShellGeometry x ((geometricFrozenFamily hx g).mapped G) :=
    { U := U, v := v, W := T, D := g.D, C := g.C doubleC, R := g.R, b := g.b
      U_lower := hact.1, v_lower := hv1, W_lower := hT1
      D_lower := hlower.1, C_lower := hC1, R_nonneg := (g.R_pos hxold).le, b_lower := hb1
      U_upper := hupper.1.trans hx3, v_upper := hupper.2.1.trans hx3
      W_upper := hTL.trans (hupper.2.2.2.2.trans hx3)
      D_upper := hupper.2.2.1.trans hx3, C_upper := hupper.2.2.2.1.trans hx3
      level_upper := hlevel, W_level := hTL, C_DU := hCDU
      U_model := hUu, v_model := hvu, D_model := hdc.2.1, C_model := hdc.2.2.2
      completion_level := fun j hj => (typeIIShared_second_rounded_scale_le
        (by have hh := completionHeight_ge_two (ε := spectralLoss) (V := v) (C := g.C doubleC) (D := g.D) hx1
              (by norm_num [spectralLoss]); linarith) hj).trans hHC
      radial_lower := fun j hj => rounded_physical_scale_M0 hx hlower.1 hlower.2 hv1
        (zero_lt_one.trans hact.1) (zero_lt_one.trans_le hT1) hTL hj
      radial_upper := fun j _ => sourceWindowY_upper hx1 hU0 hv0 (zero_le_one.trans hC1)
        hupper.1 hupper.2.1 hupper.2.2.2.1 hT1 j }
  exact ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, g.b_small hxold⟩

end
end Erdos287.ClassicalDI.SharedShort
