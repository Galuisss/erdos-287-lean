import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellData
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26

namespace SharedShortNativeShellData

variable {N : ℝ} (g : SharedShortNativeShellData N)

theorem V_cap : (g.V : ℝ) ≤ N ^ (3 : ℕ) := by
  have hv : (0 : ℝ) ≤ g.V := Nat.cast_nonneg _
  exact (by linarith only [hv] : (g.V : ℝ) ≤ 2 * g.V).trans g.V_upper

theorem Ns_cap : ∀ n ∈ g.Ns, (n : ℝ) ≤ N ^ (3 : ℕ) := by
  intro n hn
  have hh : (n : ℝ) ≤ 2 * g.V := by exact_mod_cast (mem_Ico.mp (g.Ns_window hn)).2.le
  exact hh.trans g.V_upper

theorem Kt_cap : (g.Kt : ℝ) ≤ N ^ (3 : ℕ) :=
  g.KtS.trans ((div_le_self (Nat.cast_nonneg _) g.S_lower).trans g.V_cap)

theorem C_pos (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 < g.C :=
  (Real.rpow_pos_of_pos (pos_of_M26_quarter_le hN) _).trans_le g.C_lower

theorem C_one (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 1 ≤ g.C :=
  (Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans g.C_lower

theorem UV_cap (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : g.U * g.v ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  calc
    _ ≤ N * N := mul_le_mul g.U_upper g.v_upper (zero_le_one.trans g.v_lower) hN0.le
    _ = N ^ (2 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hN1 (by norm_num)

theorem height_cap (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : DITail.height N g.v g.C g.D ≤ N ^ (10 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hω : N ^ DITail.omega ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega] : DITail.omega ≤ 1)
  have h10 : (10 : ℝ) ≤ N := by
    exact ((by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 hN)).trans hω
  have hratio : g.v * g.C / g.D ≤ N ^ (2 : ℕ) := by
    apply (div_le_self (mul_nonneg (zero_le_one.trans g.v_lower) (g.C_pos hN).le) g.D_lower).trans
    convert mul_le_mul g.v_upper g.C_upper (g.C_pos hN).le hN0.le using 1 <;> ring
  have hmax : max 1 (g.v * g.C / g.D) ≤ N ^ (2 : ℕ) := max_le (one_le_pow₀ hN1) hratio
  unfold DITail.height
  calc
    _ ≤ N * N * N ^ (2 : ℕ) := by gcongr
    _ = N ^ (4 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hN1 (by norm_num)

theorem hIndex_count (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : ((g.hIndex + 1 : ℕ) : ℝ) ≤ N ^ DITail.omega := by
  have hh := DITail.height_ge_two (X := N) (V := g.v) (C := g.C) (D := g.D) (one_lt_of_M26_quarter_le hN).le
  exact secondHRoundIndex_budget_M26 hN (by linarith only [hh]) (g.height_cap hN)

def radialY (j : ℕ) : ℝ := g.v * g.C * Real.sqrt g.U / (2 * Real.pi * Real.sqrt (secondHWindowScale j * g.T))

theorem radialY_lower (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {j : ℕ} (hj : j ∈ range (g.hIndex + 1)) :
    100 * Real.exp 6 ≤ g.radialY j :=
  typeIIShared_second_rounded_physical_scale_M26 hN g.D_lower g.C_lower g.v_lower
    (zero_lt_one.trans g.U_lower) (zero_lt_one.trans_le g.T_lower) g.TL hj

theorem radialY_upper (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (j : ℕ) : g.radialY j ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hU0 := zero_lt_one.trans g.U_lower
  have hv0 := zero_lt_one.trans_le g.v_lower
  have hC0 := g.C_pos hN
  have hUN : g.U ≤ N ^ (2 : ℕ) := g.U_upper.trans (by nlinarith only [hN1])
  have hUsqrt : Real.sqrt g.U ≤ N := Real.sqrt_le_iff.mpr ⟨hN0.le, hUN⟩
  have hP := secondHWindowScale_one_le j
  have hprod : 1 ≤ secondHWindowScale j * g.T := one_le_mul_of_one_le_of_one_le hP g.T_lower
  have hsqrt : 1 ≤ Real.sqrt (secondHWindowScale j * g.T) := Real.one_le_sqrt.mpr hprod
  have hpi : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hden : 1 ≤ 2 * Real.pi * Real.sqrt (secondHWindowScale j * g.T) :=
    one_le_mul_of_one_le_of_one_le hpi hsqrt
  apply (div_le_self (by positivity : 0 ≤ g.v * g.C * Real.sqrt g.U) hden).trans
  have he := mul_le_mul (mul_le_mul g.v_upper g.C_upper (g.C_pos hN).le hN0.le) hUsqrt
    (Real.sqrt_nonneg _) (by positivity : 0 ≤ N * N)
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using he

theorem mainSize_one (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 1 ≤ g.mainSize := by
  have hq : (1 : ℝ) ≤ g.Q := by exact_mod_cast g.Q_pos
  have hv : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos
  have hH : (1 : ℝ) ≤ g.Hcap := (one_le_pow₀ hq).trans g.QH
  have hp : 1 ≤ (g.V : ℝ) ^ (7 / 2 : ℝ) := Real.one_le_rpow hv (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq g.R_lower) hp) hH) (le_max_left _ _)

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
