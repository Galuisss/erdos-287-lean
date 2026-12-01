import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open Filter
open scoped Topology

lemma power_log_contradiction {a b c C D : ℝ} (ha : 0 < a) (hab : b < a) (hc : 0 < c)
    (h : ∀ᶠ Y : ℝ in atTop, c*Y^a ≤ C*Y^b+D*(1+Real.log (2*Y))) : False := by
  have hp : Tendsto (fun Y : ℝ => Y^b/Y^a) atTop (𝓝 0) := by
    have hh := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [← Real.rpow_sub hY]
    congr 1
    ring
  have hi : Tendsto (fun Y : ℝ => 1/Y^a) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop ha).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    rw [Real.rpow_neg hY,one_div]
  have hl := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hlim : Tendsto (fun Y : ℝ => (C*Y^b+D*(1+Real.log (2*Y)))/Y^a) atTop (𝓝 0) := by
    have hh := (hp.const_mul C).add (((hi.const_mul (1+Real.log 2)).add hl).const_mul D)
    simp only [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) hY.ne']
    ring
  have hh : c ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    have hpY : 0 < Y^a := Real.rpow_pos_of_pos hY0 a
    exact (le_div_iff₀ hpY).mpr hY
  linarith

end
end Erdos287.ClassicalDI.Selberg
