import Erdos287.KuznetsovRadial.SameSignOrdinaryLinearArithmetic
import Erdos287.KuznetsovRadial.SameSignMixedSourceGeometry

/-! Actual Weil-dominated convergence of the ordinary source geometry. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma ordinaryPhysicalGeometricSum_eq_tsum_of_zero {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ)
    (hzero : ∀ x, 0 < x → x < l → φ x = 0) :
    ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl φ =
      ∑' q : Modulus N, ordinaryLinearGeometricTerm n m φ q := by
  classical
  symm
  apply tsum_eq_sum
  intro q hq
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q < l := by
    exact lt_of_not_ge (fun h => hq ((mem_ordinaryPhysicalModuli_iff _ _ hl q).mpr h))
  have hz := hzero _ (ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q) hx
  simp only [ordinaryLinearGeometricTerm, hz, smul_zero, mul_zero]


/-- The full genuine ordinary modulus sum converges to the physical Neumann complement. -/
theorem ordinary_source_geometry_tendsto {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : Modulus N,
      ordinaryLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : Modulus N, ordinaryLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_ordinaryLinearGeometricMajorant n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / (q.val : ℝ) : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_ordinaryLinearGeometricTerm_le hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply ordinaryPhysicalGeometricSum_eq_tsum_of_zero hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl


end

end Erdos287.KuznetsovRadial
