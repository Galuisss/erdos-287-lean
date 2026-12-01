module

public import Erdos287.SpectralGap.GlobalDefectTail

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

def allCuspFormUnitImage {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  (surfaceEnergyEmbedding hN).j '' {v | v ∈ allCuspFormSpace hN ∧ ‖v‖ ≤ 1}

set_option maxHeartbeats 800000 in
/-- The entire genuine all-cusp kernel in the original Friedrichs form completion has compact
inclusion in the original quotient-area `L²`. -/
theorem isCompact_closure_allCuspFormUnitImage {N : ℕ} (hN : 0 < N) :
    IsCompact (closure (allCuspFormUnitImage hN)) := by
  have htb : TotallyBounded (surfaceDomainInclusion N '' allCuspFormUnitImage hN) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    let B0 := 2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) * (1 + Real.pi)
    let G0 := 2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi)
    have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
    have hG0 : 0 ≤ G0 := by dsimp [G0]; positivity
    let η := min 1 (Real.sqrt (ε ^ 2 / (16 * (B0 + 1))))
    have hηpos : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hηone : η ≤ 1 := min_le_left _ _
    have hηsq : η ^ 2 ≤ ε ^ 2 / (16 * (B0 + 1)) := by
      have hl := min_le_right (1 : ℝ) (Real.sqrt (ε ^ 2 / (16 * (B0 + 1))))
      have hs := Real.sq_sqrt (show 0 ≤ ε ^ 2 / (16 * (B0 + 1)) by positivity)
      dsimp only [η]
      nlinarith [Real.sqrt_nonneg (ε ^ 2 / (16 * (B0 + 1)))]
    have hηbudget : (2 + 2 * B0) * η ^ 2 ≤ ε ^ 2 / 8 := by
      have hh := mul_le_mul_of_nonneg_left hηsq (show 0 ≤ 16 * (B0 + 1) by positivity)
      rw [mul_div_cancel₀ _ (show 16 * (B0 + 1) ≠ 0 by positivity)] at hh
      nlinarith
    obtain ⟨H, hH1, hHsmall⟩ := exists_nat_inverse_square_lt
      (show 0 ≤ G0 * 4 by positivity) (show 0 < ε ^ 2 / 16 by positivity)
    have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hcore := isCompact_congruenceCore hN (H : ℝ)
    obtain ⟨b, B, hb, hbB, J, hcover⟩ := compact_subset_finite_cuspBoxes hcore
    let S := (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) * 4
    have hS : 0 ≤ S := by dsimp [S]; positivity
    obtain ⟨K, hK1, hKsmall⟩ := exists_nat_inverse_square_lt hS
      (show 0 < ε ^ 2 / 16 by positivity)
    have hKpos : 0 < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
    let Q : Set (BoundedContinuousFunction UpperHalfPlane ℂ) := closure {g |
      ∃ F : smoothL2Domain N, g = clippedPartialSum F (horizontalCutoff K) hb hbB.le ∧
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 ∧
        IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
        (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4}
    have hQ : IsCompact Q := isCompact_closure_clippedPartialSum hN
      (horizontalCutoff K) hb hbB (by norm_num) (by norm_num)
    let A := domainCoreApproximation hN (congruenceCore N H) hcore.measurableSet
    refine ⟨A '' Q, hQ.image A.continuous, ?_⟩
    rintro _ ⟨u, ⟨v, ⟨hv, hvnorm⟩, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v hηpos
    have hwnorm : ‖w‖ < 2 := by
      have ht := dist_triangle (w : SurfaceFormDomain hN) v 0
      rw [dist_zero_right, dist_zero_right, dist_comm (w : SurfaceFormDomain hN) v,
        UniformSpace.Completion.norm_coe] at ht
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
    have hm0 : 0 ≤ ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      integral_nonneg (PeriodizationEnergy.energy_nonneg _)
    have hmass : (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 := by
      change ‖w‖ ^ 2 = _ + _ at hn
      nlinarith [norm_nonneg w]
    have henergy : (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4 := by
      change ‖w‖ ^ 2 = _ + _ at hn
      nlinarith [norm_nonneg w]
    let g := clippedPartialSum F (horizontalCutoff K) hb hbB.le
    refine ⟨A g, ⟨g, subset_closure ⟨F, rfl, hmass, hE, henergy⟩, rfl⟩, ?_⟩
    have hlocal : (K : ℝ) ^ 2 * (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S :=
      (smooth_compact_fourier_tail_le hN F hE hcore hb hbB.le J hcover K).trans
        (mul_le_mul_of_nonneg_left henergy (by positivity))
    have hlocal' : (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S / (K : ℝ) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hKpos)).mpr
      nlinarith
    have htail : (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
        B0 * η ^ 2 + (G0 * 4) / (H : ℝ) ^ 2 := by
      have hh := global_tail_integral_le_defect_inverse_square hN F hE hv hHreal
      change _ ≤ B0 * ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ ^ 2 +
        (G0 / (H : ℝ) ^ 2) * _ at hh
      apply hh.trans
      have hdsq : ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      convert add_le_add (mul_le_mul_of_nonneg_left hdsq hB0)
        (mul_le_mul_of_nonneg_left henergy (show 0 ≤ G0 / (H : ℝ) ^ 2 by positivity)) using 1 <;> ring
    have herr := (domainCoreApproximation_error_le hN F hcore g).trans (add_le_add hlocal' htail)
    change ‖domainValue F - A g‖ ^ 2 ≤ _ at herr
    have hdf : ‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ < η := by
      rw [← surfaceDomainInclusion_smooth, ← map_sub, (surfaceDomainInclusion N).norm_map,
        norm_sub_rev]
      exact hd
    have hdf2 := pow_le_pow_left₀ (norm_nonneg _ ) hdf.le 2
    have htriangle := norm_add_le
      (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F)
      (domainValue F - A g)
    rw [sub_add_sub_cancel] at htriangle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    rw [dist_eq_norm]
    nlinarith [sq_nonneg (‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ -
      ‖domainValue F - A g‖), norm_nonneg
      (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - A g)]
  have ht : TotallyBounded (allCuspFormUnitImage hN) :=
    (totallyBounded_image_iff (surfaceDomainInclusion N).isometry.isUniformInducing).mp htb
  exact ht.closure.isCompact_of_isClosed isClosed_closure

end

end Erdos287.SpectralGap
