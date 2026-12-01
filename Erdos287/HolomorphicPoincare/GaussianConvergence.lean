module

public import Erdos287.HolomorphicPoincare.GaussianRegularization

/-! Local uniform convergence and the explicit nonholomorphic height derivative of Gaussian regularization. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open Set Filter UpperHalfPlane MaassPoincare EisensteinSeries
open scoped Topology

theorem gaussianSeries_tendstoLocallyUniformly {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    TendstoLocallyUniformly
      (fun s : Finset (CuspCoset N) => fun z => ∑ q ∈ s, gaussianTerm n ε q z)
      (gaussianSeries N n ε) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_im.continuousOn
  have hs : Summable (fun q : CuspCoset N => ‖rowVector q‖ ^ (-(4 : ℝ))) :=
    (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 4)).comp_injective rowVector_injective
  apply tendstoUniformlyOn_tsum (hu := hs.mul_left
    ((max B 0 / ε) * r ⟨⟨A, b⟩, hb⟩ ^ (-(4 : ℝ))))
  intro q z hz
  have hZ : z.im ≤ max B 0 :=
    ((le_abs_self z.im).trans (hB z hz)).trans (le_max_left B 0)
  calc
    _ ≤ (z.im / ε) * ‖term 2 n q z‖ := norm_gaussianTerm_le_weightFour n hε q z
    _ ≤ (max B 0 / ε) * ‖term 2 n q z‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ hε.le) (norm_nonneg _)
    _ ≤ (max B 0 / ε) *
        (r ⟨⟨A, b⟩, hb⟩ ^ (-(4 : ℝ)) * ‖rowVector q‖ ^ (-(4 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_term_le_verticalStrip 2 n q hb (hKb hz)
    _ = _ := by ring

theorem gaussianSeries_continuous {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gaussianSeries N n ε) := by
  apply (gaussianSeries_tendstoLocallyUniformly (N := N) n hε).continuous
  apply Filter.Frequently.of_forall
  intro s
  exact continuous_finset_sum s (fun q _ => gaussianTerm_continuous n ε q)

/-- The nonholomorphic regularization has this explicit derivative in the height coordinate. -/
lemma hasDerivAt_gaussianFactor (ε : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Real.exp (-ε / t))
      ((ε / y ^ 2) * Real.exp (-ε / y)) y := by
  have hh := ((hasDerivAt_const y (-ε)).div (hasDerivAt_id y) hy.ne').exp
  convert hh using 1
  · rfl
  · simp only [Pi.div_apply, id_eq, zero_mul, mul_one, sub_neg_eq_add, zero_add]
    ring

lemma gaussianFactor_derivative_bound {ε b y : ℝ} (hε : 0 ≤ ε) (hb : 0 < b) (hy : b ≤ y) :
    |(ε / y ^ 2) * Real.exp (-ε / y)| ≤ ε / b ^ 2 := by
  have hy0 : 0 < y := hb.trans_le hy
  rw [abs_of_nonneg (by positivity)]
  have he : Real.exp (-ε / y) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hy0.le)
  calc
    _ ≤ ε / y ^ 2 := mul_le_of_le_one_right (by positivity) he
    _ ≤ ε / b ^ 2 := div_le_div_of_nonneg_left hε (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le hy 2)

end

end Erdos287.HolomorphicPoincare
