import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DividedModel
import Erdos287.ClassicalDI.SharedShort.FrozenFamily
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyPhysical
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyRound

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

private theorem geometric_short_cap {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) : 2 * (g.V : ℝ) ≤ x ^ (3 : ℕ) := by
  have hk : 4 * g.V ^ 2 ∈ g.K := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hh : 4 * (g.V : ℝ) ^ 2 ≤ x ^ (3 : ℕ) :=
    by exact_mod_cast ((g.carrier_caps (Threshold.legacy_quarter_le hx)).1 _ hk).2
  have hV1 : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos (Threshold.legacy_quarter_le hx)
  have hvv : (g.V : ℝ) ≤ (g.V : ℝ) ^ 2 := le_self_pow₀ hV1 (by decide : (2 : ℕ) ≠ 0)
  linarith only [hh, hvv, (show (0 : ℝ) ≤ g.V from Nat.cast_nonneg _)]

/-- Reuse the scalar support geometry with the original coefficient, phase and inner scale. -/
def geometricMappedFamily {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) : MappedFamilyData x :=
  { A := g.Qs, Ns := g.Ns, Hs := g.Hs, K := g.K, Js := g.Js, W := g.W.erase 0
    Q := g.Q, V := g.V, Y := g.Y, Kt := g.Kt, ell := g.ℓ
    scale := g.scale, leftDiv := g.dL, rightMul := g.cl.auxRight
    J := g.J, beta := g.β, mellin := g.τ, phaseLeft := g.x, phaseRight := g.y
    frequency := g.a, S := g.S
    Q_pos := g.Q_pos, V_pos := g.V_pos (Threshold.legacy_quarter_le hx), Kt_pos := g.Kt_pos
    rightMul_pos := g.aux_right_pos
    A_window := g.Qs_window, Ns_window := g.Ns_window, Hs_window := g.Hs_window
    Ns_cap := fun n hn => (show (n : ℝ) ≤ 2 * g.V by
      exact_mod_cast (mem_Ico.mp (g.Ns_window hn)).2.le).trans (geometric_short_cap hx g)
    Kt_cap := by
      calc
        (g.Kt : ℝ) ≤ (g.V : ℝ) / (g.S : ℝ) := g.KtS
        _ ≤ g.V := div_le_self (Nat.cast_nonneg g.V) (by exact_mod_cast g.S_pos)
        _ ≤ 2 * g.V := le_mul_of_one_le_left (Nat.cast_nonneg g.V) (by norm_num : (1 : ℝ) ≤ 2)
        _ ≤ x ^ (3 : ℕ) := geometric_short_cap hx g

    J_support := g.J_support
    S_pos := by exact_mod_cast g.S_pos
    QY := g.QY, KtS := g.KtS, YS := g.YS, QQ := g.QQ
    beta_bound := g.β_bound, frequency_ne := g.a_ne
    K_support := (g.carrier_caps (Threshold.legacy_quarter_le hx)).1
    Js_support := (g.carrier_caps (Threshold.legacy_quarter_le hx)).2.1
    W_support := (g.carrier_caps (Threshold.legacy_quarter_le hx)).2.2 }

def geometricFrozenFamily {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) : FrozenFamilyData x :=
  { coefficients := geometricMappedFamily hx g
    cl := g.cl, delta := g.F * g.cl.overlap, dL := g.dL, dR := g.dR
    delta_pos := Nat.mul_pos g.F_pos g.overlap_pos
    auxLeft_pos := g.aux_left_pos, auxRight_pos := g.aux_right_pos
    auxLeft_dvd := g.aux_left_dvd.trans (dvd_mul_left g.cl.overlap g.F)
    dL_pos := g.dL_pos, dR_pos := g.dR_pos
    scale_eq := rfl, leftDiv_eq := rfl, rightMul_eq := rfl, J_eq := rfl
    joined_support := fun q hq k hk => sharedShortUniformJoinedLevels_support g.Qs g.Q g.V
      g.Q_pos (g.V_pos (Threshold.legacy_quarter_le hx)) g.Qs_window q hq k hk }

theorem geometric_physical_window {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) (doubleC : Bool) :
    1 ≤ g.D ∧ 1 ≤ g.C doubleC ∧ g.D ≤ g.R ∧ g.C doubleC ≤ g.R * g.V := by
  have hxold := Threshold.legacy_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le hxold).le
  have hV0 : (0 : ℝ) < g.V := by exact_mod_cast g.V_pos hxold
  have hV1 : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos hxold
  have hb1 : 1 ≤ g.b := (by norm_num : (1 : ℝ) ≤ 2).trans g.b_bounds.1
  have hd := sharedShort_divided_physical_model (g.R_pos hxold) hV0 g.cl.mainLeft g.cl.mainRight
    g.main_left_pos g.main_right_pos hb1 g.b_bounds.2.2.2.1 g.b_bounds.2.2.2.2 doubleC
  have hl := sharedShort_native_model_lower hx1 (zero_lt_one.trans_le hb1) (g.b_coarse hxold)
    hV1 g.R_lower hd.1 hd.2.2.1
  have hu := sharedShort_divided_physical_upper (g.R_pos hxold).le hV0.le g.cl.mainLeft g.cl.mainRight
    g.main_left_pos g.main_right_pos doubleC
  exact ⟨hl.1, (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans hl.2, hu.1, hu.2⟩

theorem geometric_family_eq {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (g : SharedShortFrozenFamilyData x) (D C G : ℝ) :
    (geometricFrozenFamily hx g).family D C G =
      sharedShortFrozenSmoothedFamily D C (g.F * g.cl.overlap) g.cl G g.Qs g.K g.Kt g.ℓ
        g.Ns g.Hs g.W g.dL g.dR g.β g.τ g.x g.y g.a := by
  have hzero : (0 : ℤ) ∈ g.W :=
    (DIPoisson.mem_finiteFrequencies _ _).mpr (by simp only [Int.natAbs_zero]; exact Nat.zero_le _)
  change sharedShortFrozenSmoothedFamily D C (g.F * g.cl.overlap) g.cl G g.Qs g.K g.Kt g.ℓ
      g.Ns g.Hs (insert 0 (g.W.erase 0)) g.dL g.dR g.β g.τ g.x g.y g.a = _
  rw [insert_erase hzero]

end
end Erdos287.ClassicalDI.SharedShort
