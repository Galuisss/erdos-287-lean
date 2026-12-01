import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenStretch

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M26 DICutoff.order sharedShortProductColumn
namespace SharedShortFrozenFamilyData
variable {N : ℝ} (g : SharedShortFrozenFamilyData N)

theorem fixed_small (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : (32 : ℝ) ≤ N ^ DITail.omega :=
  (by norm_num : (32 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)

theorem omega_small (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : N ^ DITail.omega ≤ N ^ (1 / 1000 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega])

theorem V_pos (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 < g.V := by
  have he := (Real.rpow_pos_of_pos (pos_of_M26_quarter_le hN) _).trans_le g.V_lower
  exact_mod_cast he

theorem V_eight (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 8 ≤ g.V := by
  have he : (8 : ℝ) ≤ g.V := ((by norm_num : (8 : ℝ) ≤ 32).trans (fixed_small hN)).trans
    ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega] : DITail.omega ≤ 1 / 25)).trans g.V_lower)
  exact_mod_cast he

theorem R_pos (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 < g.R :=
  (Real.rpow_pos_of_pos (pos_of_M26_quarter_le hN) _).trans_le g.R_lower

theorem Y_pos : 0 < g.Y := by
  have hq : (1 : ℝ) ≤ g.Q := by exact_mod_cast g.Q_pos
  have hy : (1 : ℝ) ≤ g.Y := (one_le_pow₀ hq).trans g.QY
  exact_mod_cast hy

theorem scale_pos : 0 < g.scale := Nat.mul_pos (Nat.div_pos
  (Nat.le_of_dvd (Nat.mul_pos g.F_pos g.overlap_pos) (g.aux_left_dvd.trans (dvd_mul_left g.cl.overlap g.F))) g.aux_left_pos) g.dR_pos

theorem b_bounds : 2 ≤ g.b ∧ 8 * (g.scale : ℝ) ≤ g.b ∧ 2 * (g.dL : ℝ) ≤ g.b ∧
    2 * (g.cl.mainLeft : ℝ) ≤ g.b ∧ 2 * (g.cl.mainRight : ℝ) ≤ g.b := by
  have he := sharedShort_frozen_stretch g.F g.cl.overlap g.dL g.dR g.cl.auxLeft g.cl.mainLeft g.cl.mainRight
    g.F_pos g.overlap_pos g.dL_pos g.dR_pos g.main_left_le g.main_right_le
  dsimp only [b, bNat, scale]
  exact_mod_cast he

theorem b_small (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : g.b ≤ N ^ (4 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hprod : ((g.dL * g.dR : ℕ) : ℝ) ≤ N ^ DITail.omega := g.dilation_small
  calc
    _ = 32 * (g.F : ℝ) * g.cl.overlap * ((g.dL * g.dR : ℕ) : ℝ) := by dsimp only [b, bNat]; push_cast; ring
    _ ≤ N ^ DITail.omega * N ^ DITail.omega * N ^ DITail.omega * N ^ DITail.omega := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (fixed_small hN) g.F_small (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _))
        g.overlap_small (Nat.cast_nonneg _) (by positivity)) hprod (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem b_coarse (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : g.b ≤ N ^ (1 / 1000 : ℝ) :=
  (g.b_small hN).trans (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega]))

theorem beta_bound : ∀ q₁ ∈ g.Qs, ∀ q₂ ∈ g.Qs, ∀ t ∈ Icc 1 g.Kt, ∀ n ∈ g.Ns, ‖g.beta q₁ q₂ t n‖ ≤ N ^ DITail.omega := by
  intro q₁ hq₁ q₂ hq₂ t ht n hn
  unfold beta sharedShortAuxClassCoefficient
  split_ifs
  · exact g.β_bound q₁ hq₁ q₂ hq₂ t ht n hn
  · simpa only [norm_zero] using (norm_nonneg (g.β q₁ q₂ t n)).trans (g.β_bound q₁ hq₁ q₂ hq₂ t ht n hn)

theorem J_support : ∀ q₁ ∈ g.Qs, ∀ q₂ ∈ g.Qs, Nat.lcm q₁ q₂ ∣ g.J q₁ q₂ ∧ 0 < g.J q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂
  exact ⟨sharedShortMappedClassPeriod_lcm_dvd _ _ _ _ _ _ _
    (g.aux_left_dvd.trans (dvd_mul_left g.cl.overlap g.F)) (g.aux_right_dvd.trans (dvd_mul_left g.cl.overlap g.F)),
    sharedShortMappedClassPeriod_pos _ _ _ _ _ _ _ (Nat.mul_pos g.F_pos g.overlap_pos) g.aux_left_pos g.aux_right_pos g.dL_pos g.dR_pos
      (g.Q_pos.trans_le (mem_Ico.mp (g.Qs_window hq₁)).1) (g.Q_pos.trans_le (mem_Ico.mp (g.Qs_window hq₂)).1)⟩

theorem YS : (g.Q : ℝ) ^ 2 * g.Y ≤ g.S := by
  have hp : 0 ≤ (g.Q : ℝ) ^ 2 * g.Y := by positivity
  nlinarith only [g.strong, hp]

theorem QQ : (g.Q : ℝ) ^ 4 ≤ g.S := by
  have he := mul_le_mul_of_nonneg_left g.QY (sq_nonneg (g.Q : ℝ))
  nlinarith only [he, g.YS]

theorem carrier_caps (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∀ k ∈ g.K, 0 < k ∧ (k : ℝ) ≤ N ^ (3 : ℕ)) ∧
    (∀ j ∈ g.Js, 0 < j ∧ (j : ℝ) ≤ N ^ (3 : ℕ)) ∧
    (∀ w ∈ g.W.erase 0, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N ^ (3 : ℕ)) :=
  sharedShort_uniform_carrier_caps (one_lt_of_M26_quarter_le hN).le
    (((by norm_num : (8 : ℝ) ≤ 32).trans (fixed_small hN)).trans (omega_small hN))
    g.Q g.V g.Kt g.Y g.Q_pos (g.V_pos hN) g.Q_upper g.V_upper g.a ((g.a_abs.trans g.F_small).trans (omega_small hN))
    (by exact_mod_cast g.S_pos) g.KtS g.YS

end SharedShortFrozenFamilyData
end
end Erdos287.PairPrimeMoment
