import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyArithmetic
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeModelWindow
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedBudget

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M26 DICutoff.order sharedShortProductColumn
namespace SharedShortFrozenFamilyData
variable {N : ℝ} (g : SharedShortFrozenFamilyData N)

def uCap (g : SharedShortFrozenFamilyData N) : ℕ := 8 * g.scale * g.Q * g.V ^ 2
 def vCap (g : SharedShortFrozenFamilyData N) : ℕ := 2 * g.dL * g.Q
 def wCap (g : SharedShortFrozenFamilyData N) : ℕ := sharedShortUniformDifferenceHeight g.a g.Kt g.V g.Y
 def uIndex (g : SharedShortFrozenFamilyData N) : ℕ := secondHRoundIndex (g.uCap : ℝ)
 def vIndex (g : SharedShortFrozenFamilyData N) : ℕ := secondHRoundIndex (g.vCap : ℝ)
 def wIndex (g : SharedShortFrozenFamilyData N) : ℕ := secondHRoundIndex (g.wCap : ℝ)

theorem caps_pos (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 < g.uCap ∧ 0 < g.vCap ∧ 0 < g.wCap :=
  ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) g.scale_pos) g.Q_pos) (Nat.pow_pos (g.V_pos hN)),
    Nat.mul_pos (Nat.mul_pos (by decide) g.dL_pos) g.Q_pos,
    sharedShortUniformDifferenceHeight_pos g.a g.Kt g.V g.Y g.a_ne g.Kt_pos (g.V_pos hN) g.Y_pos⟩

theorem caps_upper (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : (g.uCap : ℝ) ≤ N ∧ (g.vCap : ℝ) ≤ N ∧ (g.wCap : ℝ) ≤ N ^ (3 : ℕ) := by
  have hb1 : 1 ≤ g.b := (by norm_num : (1 : ℝ) ≤ 2).trans g.b_bounds.1
  have hb0 : 0 ≤ g.b := zero_le_one.trans hb1
  have hupper := sharedShort_native_model_upper (one_lt_of_M26_quarter_le hN).le hb0 (g.b_coarse hN)
    (Nat.cast_nonneg g.Q) g.Q_upper (Nat.cast_nonneg g.V) g.V_upper (g.R_pos hN).le g.R_upper
    (le_refl (g.b * g.Q * (g.V : ℝ) ^ 2)) (mul_nonneg hb0 (Nat.cast_nonneg g.Q))
    (le_refl (g.b * g.Q)) (le_refl (g.b * g.R)) (le_refl (g.b * g.R * g.V))
  have hu : (g.uCap : ℝ) ≤ g.b * g.Q * (g.V : ℝ) ^ 2 := by
    dsimp only [uCap]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.b_bounds.2.1 (Nat.cast_nonneg g.Q)) (sq_nonneg (g.V : ℝ))
  have hv : (g.vCap : ℝ) ≤ g.b * g.Q := by
    dsimp only [vCap]
    push_cast
    exact mul_le_mul_of_nonneg_right g.b_bounds.2.2.1 (Nat.cast_nonneg g.Q)
  have hp := (g.caps_pos hN).2.2
  have hw : (g.wCap : ℤ) ∈ g.W.erase 0 := by
    refine mem_erase.mpr ⟨by exact_mod_cast hp.ne', ?_⟩
    exact (DIPoisson.mem_finiteFrequencies _ _).mpr (by simp only [Int.natAbs_natCast]; exact le_rfl)
  have hh := (g.carrier_caps hN).2.2 _ hw
  exact ⟨hu.trans hupper.1, hv.trans hupper.2.1, by simpa only [Int.natAbs_natCast] using hh.2⟩

theorem index_counts (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ((g.uIndex + 1 : ℕ) : ℝ) ≤ N ^ DITail.omega ∧ ((g.vIndex + 1 : ℕ) : ℝ) ≤ N ^ DITail.omega ∧
      ((g.wIndex + 1 : ℕ) : ℝ) ≤ N ^ DITail.omega := by
  have hp := g.caps_pos hN
  have hu := g.caps_upper hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hN10 : N ≤ N ^ (10 : ℕ) := le_self_pow₀ hN1 (by decide)
  have hN310 : N ^ (3 : ℕ) ≤ N ^ (10 : ℕ) := pow_le_pow_right₀ hN1 (by norm_num)
  exact ⟨secondHRoundIndex_budget_M26 hN (by exact_mod_cast hp.1) (hu.1.trans hN10),
    secondHRoundIndex_budget_M26 hN (by exact_mod_cast hp.2.1) (hu.2.1.trans hN10),
    secondHRoundIndex_budget_M26 hN (by exact_mod_cast hp.2.2) (hu.2.2.trans hN310)⟩

theorem rounded_decomposition (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (doubleC : Bool) :
    g.family doubleC - g.zero doubleC =
      ∑ ju ∈ range (g.uIndex + 1), ∑ jv ∈ range (g.vIndex + 1), ∑ negativeW : Bool, ∑ jw ∈ range (g.wIndex + 1),
        g.shell doubleC negativeW (secondHWindowScale ju) (secondHWindowScale jv) (secondHWindowScale jw) := by
  have hpos := g.caps_pos hN
  have hu := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.uCap by exact_mod_cast hpos.1)).1
  have hv := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.vCap by exact_mod_cast hpos.2.1)).1
  have hw := (secondHRoundHeight_bounds (show (1 : ℝ) ≤ g.wCap by exact_mod_cast hpos.2.2)).1
  apply sharedShortFrozenSmoothedFamily_sub_zero_rounded g.D (g.C doubleC) (g.F * g.cl.overlap) g.cl _ g.Qs g.K g.Kt g.ℓ g.Ns g.Hs
    g.W (by exact (DIPoisson.mem_finiteFrequencies _ _).mpr (by simp only [Int.natAbs_zero]; exact Nat.zero_le _)) g.dL g.dR
    (Nat.mul_pos g.F_pos g.overlap_pos) g.aux_left_pos g.aux_right_pos
    (g.aux_left_dvd.trans (dvd_mul_left g.cl.overlap g.F)) g.dL_pos g.dR_pos
    (fun q hq ↦ g.Q_pos.trans_le (mem_Ico.mp (g.Qs_window hq)).1) g.β g.τ g.x g.y g.a g.Js
    (fun q hq k hk ↦ sharedShortUniformJoinedLevels_support g.Qs g.Q g.V g.Q_pos (g.V_pos hN) g.Qs_window q hq k hk)
    (fun j hj ↦ ((g.carrier_caps hN).2.1 j hj).1) g.uIndex g.vIndex g.wIndex
  · intro j hj
    have hh := Nat.mul_le_mul_left g.scale (mem_Icc.mp hj).2
    have he : g.scale * j ≤ g.uCap := by dsimp only [uCap] at *; nlinarith only [hh]
    exact he.trans (by exact_mod_cast hu)
  · intro q hq
    have he : (q / g.cl.auxRight) * g.dL ≤ g.vCap := by
      have hh := Nat.mul_le_mul_right g.dL ((Nat.div_le_self q g.cl.auxRight).trans (mem_Ico.mp (g.Qs_window hq)).2.le)
      dsimp only [vCap]
      nlinarith only [hh]
    exact he.trans (by exact_mod_cast hv)
  · intro w hww
    apply mem_erase.mpr
    refine ⟨(mem_erase.mp hww).1, ?_⟩
    have hh := (DIPoisson.mem_finiteFrequencies _ _).mp (mem_erase.mp hww).2
    exact (DIPoisson.mem_finiteFrequencies _ _).mpr (hh.trans (by exact_mod_cast hw))

end SharedShortFrozenFamilyData
end
end Erdos287.PairPrimeMoment
