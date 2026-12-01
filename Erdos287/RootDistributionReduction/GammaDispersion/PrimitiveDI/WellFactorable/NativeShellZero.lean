import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JointZeroScaled

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

namespace SharedShortNativeShellData

variable {N : ℝ} (g : SharedShortNativeShellData N)

theorem zero_bound (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (negativeW : Bool) :
    ‖g.frequency negativeW 0‖ ≤ N ^ ((10 + 3 * (g.κ : ℝ)) * DITail.omega) * g.mainSize := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hωN : N ^ DITail.omega ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega] : DITail.omega ≤ 1)
  have hN4 : (4 : ℝ) ≤ N :=
    ((by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)).trans hωN
  have h2N : (2 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  have hb0 : 0 ≤ g.b := zero_le_one.trans g.b_lower
  have hR0 : 0 ≤ g.R := zero_le_one.trans g.R_lower
  have hU0 := (zero_lt_one.trans g.U_lower).le
  have hv0 := zero_le_one.trans g.v_lower
  have hT0 := zero_le_one.trans g.T_lower
  have hQ : (1 : ℝ) ≤ g.Q := by exact_mod_cast g.Q_pos
  have hV : (1 : ℝ) ≤ g.V := by exact_mod_cast g.V_pos
  have h4N : 4 * N ≤ N ^ (2 : ℕ) := by nlinarith only [hN4]
  have h23 : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) := pow_le_pow_right₀ hN1 (by norm_num)
  have hVN : 4 * g.v ≤ N ^ (3 : ℕ) :=
    (mul_le_mul_of_nonneg_left g.v_upper (by norm_num)).trans (h4N.trans h23)
  have hWN : 2 * g.T ≤ N ^ (3 : ℕ) := by
    apply (mul_le_mul_of_nonneg_left g.T_upper (by norm_num : (0 : ℝ) ≤ 2)).trans
    exact (by linarith only [hN0] : 2 * N ≤ 4 * N).trans (h4N.trans h23)
  let Us := typeISecondWindowPNats g.U
  let Vs := typeISecondWindowPNats g.v
  let Ws := sharedShortSignedWindow negativeW g.T
  let E := DITail.coefficientMass Us Vs Ws (fun u v w ↦ g.B u v w)
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz := sharedShort_joint_poisson_zero_M26 hN (zero_le_one.trans g.D_lower) (g.C_pos hN)
    g.v_lower (by linarith only [g.T_lower] : 1 ≤ 2 * g.T) hVN hWN Us Vs (typeISecondCompactPNats g.C) Ws
    (by
      intro v hv
      have hh := frequencyWindow_bounds hv0 (mem_subtype.mp hv)
      exact ⟨hh.1, hh.2.trans (by linarith only [hv0])⟩)
    (fun w hw ↦ sharedShortSignedWindow_ne_zero negativeW g.T w hw)
    (fun w hw ↦ (sharedShortSignedWindow_bounds negativeW hT0 w hw).2) (fun u v w ↦ g.B u v w)
  have hbZ : 1 ≤ 2 * g.b := by linarith only [g.b_lower]
  have hbZN : 2 * g.b ≤ N ^ (((g.κ + 1 : ℕ) : ℝ) * DITail.omega) := by
    apply (mul_le_mul h2N g.b_upper hb0 (Real.rpow_nonneg hN0.le _)).trans_eq
    rw [← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hc : (Us.card : ℝ) ≤ 2 * (2 * g.b) * g.Q * (g.V : ℝ) ^ 2 := by
    apply (sharedShort_window_pnats_card hU0).trans
    have he := mul_le_mul_of_nonneg_left g.U_model_upper (by norm_num : (0 : ℝ) ≤ 2)
    have hh : 0 ≤ g.b * g.Q * (g.V : ℝ) ^ 2 := by positivity
    nlinarith only [he, hh]
  have hD : g.D ≤ (2 * g.b) * g.R := by
    have hh : 0 ≤ g.b * g.R := mul_nonneg hb0 hR0
    nlinarith only [g.D_model_upper, hh]
  have hT : 2 * g.T ≤ (2 * g.b) ^ 2 * (g.Q : ℝ) ^ 2 * (g.V : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * (g.U * g.v) := mul_le_mul_of_nonneg_left g.TL (by norm_num)
      _ ≤ 2 * ((g.b * g.Q * (g.V : ℝ) ^ 2) * (g.b * g.Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul g.U_model_upper g.v_model_upper hv0 (by positivity)) (by norm_num)
      _ ≤ _ := by
        have hh : 0 ≤ g.b ^ 2 * (g.Q : ℝ) ^ 2 * (g.V : ℝ) ^ 2 := by positivity
        nlinarith only [hh]
  have he := sharedShort_joint_zero_joined_norm_M26 hN (g.κ + 1) (norm_nonneg _)
    (Nat.cast_nonneg Us.card) (zero_le_one.trans g.D_lower) (by positivity : 0 ≤ 2 * g.T) hE
    hbZ hbZN hQ hR0 hV (Nat.cast_nonneg g.Hcap) hz hc hD hT (g.mass_bound hN negativeW)
  have hp : (7 + 3 * (((g.κ + 1 : ℕ) : ℝ))) * DITail.omega = (10 + 3 * (g.κ : ℝ)) * DITail.omega := by
    push_cast
    ring
  rw [hp] at he
  apply he.trans
  dsimp only [mainSize]
  have hgain : 1 ≤ max 1 ((g.R ^ 2 / (g.Q : ℝ)) ^ (7 / 64 : ℝ)) := le_max_left _ _
  have hsize : 0 ≤ N ^ ((10 + 3 * (g.κ : ℝ)) * DITail.omega) * g.Q * g.R * (g.V : ℝ) ^ (7 / 2 : ℝ) * g.Hcap := by positivity
  convert le_mul_of_one_le_right hsize hgain using 1 <;> ring

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
