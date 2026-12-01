import Erdos287.KuznetsovRadial.SameSignMixedLinearArithmetic
import Erdos287.KuznetsovRadial.SameSignVolterraCutoffBounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! Genuine Weil-dominated convergence of the expanding mixed-cusp source geometry. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

lemma sameSignVolterraTransform_zero_of_small {φ : ℝ → ℂ} {l U x : ℝ}
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) (hxl : x < l) :
    sameSignVolterraTransform φ x = 0 := by
  have hz (p : ℝ) (hp : p ≤ x) : φ p = 0 := by
    by_contra hn
    exact (not_le_of_gt hxl) ((hcut p hn).1.trans hp)
  have hi : (∫ p in (0 : ℝ)..x, φ p *
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_of_le hx.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro p hp
    rw [hz p hp.2, zero_mul]
  rw [sameSignVolterraTransform, hz x le_rfl, hi, smul_zero, sub_zero]

lemma mixedPhysicalGeometricSum_eq_tsum_of_zero {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ)
    (hzero : ∀ x, 0 < x → x < l → φ x = 0) :
    mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl φ =
      ∑' q : MixedModulus u v, mixedLinearGeometricTerm n m φ q := by
  classical
  symm
  apply tsum_eq_sum
  intro q hq
  have hx : mixedPhysicalArgument (n : ℤ) (m : ℤ) q < l := by
    exact lt_of_not_ge (fun h => hq ((mem_mixedPhysicalModuli_iff hu hv _ _ hl q).mpr h))
  have hz := hzero _ (mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q) hx
  simp only [mixedLinearGeometricTerm, hz, smul_zero, mul_zero]

def sameSignVolterraLinearBudget {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (X : ℝ) : ℝ :=
  SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
    (1 + X ^ 2 * Real.exp (X ^ 2 / 4))

lemma sameSignVolterraLinearBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (X : ℝ) :
    0 ≤ sameSignVolterraLinearBudget g hY X := by
  unfold sameSignVolterraLinearBudget
  have hh := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (sameSignVolterraQuotientSchwartz g hY)
  positivity

/-- The full genuine mixed modulus sum converges to the physical Neumann complement. -/
theorem mixed_source_geometry_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') (Real.exp_pos (-2 * R))
        (sameSignVolterraTransform (cutoffVolterraSource g hY R))) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  let C := sameSignVolterraLinearBudget g hY X
  have hC : 0 ≤ C := sameSignVolterraLinearBudget_nonneg g hY X
  have hlim : Tendsto (fun R : ℝ => ∑' q : MixedModulus u v,
      mixedLinearGeometricTerm n m (sameSignVolterraTransform (cutoffVolterraSource g hY R)) q) atTop
      (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_mixedLinearGeometricMajorant hv n m C)
    · intro q
      exact ((sameSignVolterraTransform_cutoffVolterraSource_tendsto g hY
        (mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q)).const_smul
          (1 / mixedRealModulus q : ℝ)).const_mul _
    · apply Eventually.of_forall
      intro R q
      apply norm_mixedLinearGeometricTerm_le hu hn hm hC
      intro x hx hxX
      convert norm_sameSignVolterraTransform_cutoffVolterraSource_le g hY R hx hxX using 1
      dsimp only [C, sameSignVolterraLinearBudget]
      ring
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  symm
  apply mixedPhysicalGeometricSum_eq_tsum_of_zero hu hv hn hm (Real.exp_pos (-2 * R))
  intro x hx hxl
  exact sameSignVolterraTransform_zero_of_small
    (fun p hp => cutoffVolterraSource_support g hY hR hp) hx hxl

end

end Erdos287.KuznetsovRadial
