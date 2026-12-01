module

public import Erdos287.MaassPoincare.SmallBandCompactness.CoreRestriction
public import Erdos287.SpectralGap.GlobalRellich

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Local Rellich compactness on every genuine compact core, for the full original Friedrichs
form completion. -/
theorem surfaceFormCoreRestriction_isCompactOperator {N : ℕ} (hN : 0 < N)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    IsCompactOperator (surfaceFormCoreRestriction hN K hK.measurableSet) := by
  let R := surfaceFormCoreRestriction hN K hK.measurableSet
  let C := domainCoreCut hN K hK.measurableSet
  have ht : TotallyBounded (R '' Metric.closedBall 0 1) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    let η := min 1 (ε / (4 * (‖C‖ + 1)))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηε : ‖C‖ * η < ε / 2 := by
      have hh := mul_le_mul_of_nonneg_right
        (min_le_right (1 : ℝ) (ε / (4 * (‖C‖ + 1))))
        (show 0 ≤ 4 * (‖C‖ + 1) by positivity)
      rw [div_mul_cancel₀ _ (show 4 * (‖C‖ + 1) ≠ 0 by positivity)] at hh
      change η * (4 * (‖C‖ + 1)) ≤ ε at hh
      nlinarith [norm_nonneg C]
    obtain ⟨b, B, hb, hbB, J, hcover⟩ := compact_subset_finite_cuspBoxes hK
    let S := (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) * 4
    have hS : 0 ≤ S := by dsimp [S]; positivity
    obtain ⟨L, hL1, hLε⟩ := exists_nat_inverse_square_lt hS
      (show 0 < ε ^ 2 / 16 by positivity)
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
    let Q : Set (BoundedContinuousFunction UpperHalfPlane ℂ) := closure {g |
      ∃ F : smoothL2Domain N, g = clippedPartialSum F (horizontalCutoff L) hb hbB.le ∧
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 ∧
        IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
        (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4}
    have hQ : IsCompact Q := isCompact_closure_clippedPartialSum hN
      (horizontalCutoff L) hb hbB (by norm_num) (by norm_num)
    let A := domainCoreApproximation hN K hK.measurableSet
    refine ⟨A '' Q, hQ.image A.continuous, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hvnorm : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v hη
    have hwnorm : ‖w‖ < 2 := by
      have hh := dist_triangle (w : SurfaceFormDomain hN) v 0
      rw [dist_zero_right, dist_zero_right, dist_comm (w : SurfaceFormDomain hN) v,
        UniformSpace.Completion.norm_coe] at hh
      linarith
    let F := FormJet.coreSmooth hN w
    have hE := FormJet.coreSmooth_energy hN w
    have hvalue : smoothL2Embedding N F = (surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN) := by
      rw [FormJet.coreSmooth_embedding]
      exact ((surfacePositiveCore hN).inclusion_coe w).symm
    have hd : ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ < η := by
      rw [hvalue, ← map_sub]
      apply ((surfaceEnergyEmbedding hN).norm_le _).trans_lt
      simpa only [dist_eq_norm, norm_sub_rev] using hw
    have hn := FormJet.coreSmooth_norm_sq hN w
    rw [smoothL2Embedding_norm_sq_integral] at hn
    change ‖w‖ ^ 2 = _ + _ at hn
    have hm0 : 0 ≤ ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      integral_nonneg (PeriodizationEnergy.energy_nonneg _)
    have hmass : (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 := by nlinarith [norm_nonneg w]
    have henergy : (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4 := by
      nlinarith [norm_nonneg w]
    let g := clippedPartialSum F (horizontalCutoff L) hb hbB.le
    refine ⟨A g, ⟨g, subset_closure ⟨F, rfl, hmass, hE, henergy⟩, rfl⟩, ?_⟩
    have hlocal : (L : ℝ) ^ 2 * (∫ z in K, ‖F.val z - g z‖ ^ 2) ≤ S :=
      (smooth_compact_fourier_tail_le hN F hE hK hb hbB.le J hcover L).trans
        (mul_le_mul_of_nonneg_left henergy (by positivity))
    have hlocal' : (∫ z in K, ‖F.val z - g z‖ ^ 2) ≤ S / (L : ℝ) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hLpos)).mpr
      nlinarith
    have herr := (domainCoreCut_smooth_error_le hN F hK g).trans hlocal'
    change ‖C (domainValue F) - A g‖ ^ 2 ≤ _ at herr
    have herr' : ‖C (domainValue F) - A g‖ < ε / 4 := by
      nlinarith [norm_nonneg (C (domainValue F) - A g)]
    have hdf : ‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ < η := by
      rw [← surfaceDomainInclusion_smooth, ← map_sub, (surfaceDomainInclusion N).norm_map,
        norm_sub_rev]
      exact hd
    have hcut : ‖R v - C (domainValue F)‖ ≤ ‖C‖ * η := by
      change ‖C (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v)) - C (domainValue F)‖ ≤ _
      rw [← map_sub]
      exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdf.le (norm_nonneg _))
    have htriangle := norm_add_le (R v - C (domainValue F)) (C (domainValue F) - A g)
    rw [sub_add_sub_cancel] at htriangle
    rw [dist_eq_norm]
    linarith
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall R.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).mpr
  exact ht.closure.isCompact_of_isClosed isClosed_closure

end

end Erdos287.MaassPoincare.SmallBandCompactness
