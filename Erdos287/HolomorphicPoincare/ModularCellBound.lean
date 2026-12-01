module

public import Erdos287.HolomorphicSieve.Area
public import Mathlib.NumberTheory.ModularForms.Bounds

/-! A continuous cusp-decaying majorant is bounded on the actual finite congruence domain. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare MeasureTheory Set Filter
open scoped MatrixGroups Pointwise Topology

lemma exists_bound_fdo_of_tendsto_strip {H : UpperHalfPlane → ℝ} (hH : Continuous H)
    (ht : Tendsto H (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0)) :
    ∃ C : ℝ, ∀ z ∈ ModularGroup.fdo, H z ≤ C := by
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (eventually_inf_principal.mp hev)
  obtain ⟨C, hC⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain (max Y 1)).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨max C 1, fun z hz => ?_⟩
  by_cases hy : max Y 1 ≤ z.im
  · have hzs : z ∈ verticalStrip 1 1 := by
      refine ⟨?_, (le_max_right Y 1).trans hy⟩
      exact hz.2.le.trans (by norm_num)
    have hh := hY z ((le_max_left Y 1).trans hy) hzs
    have hh0 : |H z| < 1 := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
    have hh' : H z < 1 := (le_abs_self (H z)).trans_lt hh0
    exact hh'.le.trans (le_max_right C 1)
  · have hzc : z ∈ ModularGroup.truncatedFundamentalDomain (max Y 1) :=
      ⟨ModularGroup.fdo_subset_fd hz, (not_le.mp hy).le⟩
    exact (le_trans (le_abs_self _) (hC z hzc)).trans (le_max_left C 1)

theorem exists_bound_congruenceDomain_of_tendsto_cells {N : ℕ} [NeZero N]
    {H : UpperHalfPlane → ℝ} (hH : Continuous H)
    (ht : ∀ a : SL(2, ℤ), Tendsto (fun z => H (a • z))
      (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0)) :
    ∃ C : ℝ, ∀ z ∈ congruenceDomain N, H z ≤ C := by
  classical
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hb (q : CongruenceCoset N) : ∃ C : ℝ, ∀ z ∈ ModularGroup.fdo, H (q.out • z) ≤ C := by
    obtain ⟨a, ha⟩ := effectiveProjection_surjective q.out
    have he : (fun z : UpperHalfPlane => H (q.out • z)) = fun z => H (a • z) := by
      funext z
      rw [← ha, effectiveProjection_smul]
    have hc : Continuous (fun z : UpperHalfPlane => H (a • z)) := by
      change Continuous (fun z : UpperHalfPlane => H ((a : GL (Fin 2) ℝ) • z))
      exact hH.comp (continuous_const_smul _)
    obtain ⟨C, hC⟩ := exists_bound_fdo_of_tendsto_strip hc (ht a)
    refine ⟨C, fun z hz => ?_⟩
    rw [← ha, effectiveProjection_smul]
    exact hC z hz
  choose C hC using hb
  refine ⟨∑ q : CongruenceCoset N, |C q|, fun z hz => ?_⟩
  obtain ⟨q, hz⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact (hC q w hw).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun r _ => abs_nonneg (C r)) (Finset.mem_univ q)))

end

end Erdos287.HolomorphicPoincare
