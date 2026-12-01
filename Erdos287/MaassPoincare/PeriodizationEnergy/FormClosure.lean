module

public import Erdos287.MaassPoincare.PeriodizationEnergy.FormBound

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)

def partialPeriodization (I : Finset ℤ) : smoothL2Domain N :=
  smoothPeriodization hN (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
    (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I)

lemma partialPeriodization_core (I : Finset ℤ) :
    ∃ x : (surfacePositiveCore hN).FormCore,
      FormJet.coreSmooth hN x = partialPeriodization hN hF hb hcut I := by
  let φ := StripEnergyDensity.coefficient F
  have hφ (n : ℤ) (_hn : n ∈ I) : ContDiff ℝ ∞ (φ n) :=
    StripEnergyDensity.coefficient_contDiff hF hb hcut n
  have hφc (n : ℤ) (_hn : n ∈ I) : ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B :=
    StripEnergyDensity.coefficient_heightSupport hcut n
  let C := PoincareBound.combinationL2 hN I (fun _ => 1) φ (fun n hn => (hφ n hn).continuous) hb hφc
  let G := partialPeriodization hN hF hb hcut I
  have hraw : G.val = PoincareBound.seriesCombination N I (fun _ => 1) φ := by
    funext z
    change PoincareBound.periodization N (StripEnergyDensity.partialSum I F) z = _
    rw [PoincareBound.seriesCombination_eq_periodization hN I (fun _ => 1) φ hb
      (fun n hn y hy => (hφc n hn y hy).1) z,
      StripEnergyDensity.partialSum_eq_seedCombination]
  have hemb : smoothL2Embedding N G = C := by
    have hn := norm_smooth_sub_combination_sq hN G I (fun _ => 1) φ
      (fun n hn => (hφ n hn).continuous) hb hφc
    rw [hraw] at hn
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero] at hn
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (smoothL2Embedding N G - C)]
  have hmem := combinationL2_mem_poincareCoreDomain hN I (fun _ => 1) φ hφ hb hφc
  change C ∈ (poincareCoreOperator hN).domain at hmem
  rw [← hemb] at hmem
  have hmem' : smoothL2Embedding N G ∈ (surfacePositiveCore hN).operator.domain := hmem
  let x : (surfacePositiveCore hN).FormCore := ⟨smoothL2Embedding N G, hmem'⟩
  refine ⟨x, ?_⟩
  apply smoothL2Embedding_injective N
  simpa only [x, HilbertResolvent.PositiveCore.coreInclusion] using! FormJet.coreSmooth_embedding hN x

/-- Every actual periodization of a smooth periodic compact-positive-height seed lies in the
original completed Poincaré form domain, with its genuine value and exact Dirichlet norm. -/
lemma smoothPeriodization_mem_formDomain
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) :
    ∃ v : SurfaceFormDomain hN,
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N (smoothPeriodization hN hF hper hb hcut) ∧
      FormJet.completionJet hN v = FormJet.jet (smoothPeriodization hN hF hper hb hcut)
        (smoothPeriodization_finite_energy hN hF hper hb hcut) ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N (smoothPeriodization hN hF hper hb hcut)‖ ^ 2 +
        ∫ z in congruenceDomain N, energy (smoothPeriodization hN hF hper hb hcut).val z := by
  apply FormJet.exists_formLift_of_jet_approximation hN _ (smoothPeriodization_finite_energy hN hF hper hb hcut)
  intro ε hε
  let M := 1 + Real.pi / ((N : ℝ) * b)
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < ε ^ 2 / M := div_pos (sq_pos_of_pos hε) hM
  obtain ⟨I, hI⟩ := ((StripEnergyDensity.stripFormError_partialSum_tendsto hF hper hb hcut).eventually
    (gt_mem_nhds hδ)).exists
  obtain ⟨x, hx⟩ := partialPeriodization_core hN hF hb hcut I
  refine ⟨x, ?_⟩
  have heq : FormJet.coreJet hN x = FormJet.jet (partialPeriodization hN hF hb hcut I)
      (smoothPeriodization_finite_energy hN
        (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
        (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I)) := by
    change FormJet.jet (FormJet.coreSmooth hN x) (FormJet.coreSmooth_energy hN x) = _
    exact FormJet.jet_congr hx _ _
  rw [heq]
  have hsq := FormJet.dist_jet_sq (smoothPeriodization hN hF hper hb hcut)
    (partialPeriodization hN hF hb hcut I)
    (smoothPeriodization_finite_energy hN hF hper hb hcut)
    (smoothPeriodization_finite_energy hN
      (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
      (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I))
  have hbound := surfaceFormError_smoothPeriodization_le hN hF
    (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I) hper
    (StripEnergyDensity.partialSum_periodic I F) hb hcut (StripEnergyDensity.partialSum_heightSupport hcut I)
  have hsmall := mul_lt_mul_of_pos_left hI hM
  rw [mul_div_cancel₀ _ hM.ne'] at hsmall
  change M * StripEnergyDensity.stripFormError F (StripEnergyDensity.partialSum I F) < ε ^ 2 at hsmall
  have hless : surfaceFormError (smoothPeriodization hN hF hper hb hcut)
      (partialPeriodization hN hF hb hcut I) < ε ^ 2 := hbound.trans_lt hsmall
  change _ = surfaceFormError _ _ at hsq
  rw [← hsq] at hless
  nlinarith

end

end Erdos287.MaassPoincare.PeriodizationEnergy
