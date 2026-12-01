module

public import Erdos287.SpectralGap.SurfaceRellich
public import Erdos287.MaassPoincare.FormJet.Core

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma smoothL2Embedding_norm_sq_integral {N : ℕ} (F : smoothL2Domain N) :
    ‖smoothL2Embedding N F‖ ^ 2 = ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hn := (surfaceDomainInclusion N).norm_map (smoothL2Embedding N F)
  rw [surfaceDomainInclusion_smooth] at hn
  rw [← hn, PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [F.property.2.2.coeFn_toLp] with z hz
  change domainValue F z = F.val z at hz
  rw [hz]

/-- Genuine smooth all-cuspidal vectors inside the original completed Friedrichs form, specified
by equality of their actual value-and-gradient jets. -/
def smoothAllCuspidalFormSet {N : ℕ} (hN : 0 < N) : Set (SurfaceFormDomain hN) :=
  {v | ∃ (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)),
    IsAllCuspidal hN F ∧ FormJet.completionJet hN v = FormJet.jet F hE}

/-- The closure of genuine smooth all-cuspidal jets in the original, already constructed form. -/
def allCuspidalFormClosure {N : ℕ} (hN : 0 < N) : Set (SurfaceFormDomain hN) :=
  closure (smoothAllCuspidalFormSet hN)

lemma smoothAllCuspidalFormSet_value_and_norm {N : ℕ} (hN : 0 < N)
    {v : SurfaceFormDomain hN} (hv : v ∈ smoothAllCuspidalFormSet hN) :
    ∃ (F : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)),
      IsAllCuspidal hN F ∧ (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      ‖v‖ ^ 2 = (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨F, hE, hcusp, hjet⟩ := hv
  refine ⟨F, hE, hcusp, ?_, ?_⟩
  · rw [← FormJet.valueMap_completionJet hN v, hjet, FormJet.valueMap_jet]
  · rw [← (FormJet.completionJet hN).norm_map v, hjet, FormJet.jet_norm_sq,
      smoothL2Embedding_norm_sq_integral]

lemma form_unitBall_value_mem_compact_closure {N : ℕ} (hN : 0 < N)
    {v : SurfaceFormDomain hN} (hv : v ∈ allCuspidalFormClosure hN) (hnorm : ‖v‖ ≤ 1) :
    (surfaceEnergyEmbedding hN).j v ∈ closure (allCuspidalSurfaceFamily hN 4 4) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := (Metric.mem_closure_iff.mp hv) (min 1 (ε / 2))
    (lt_min (by norm_num) (half_pos hε))
  have hwNorm : ‖w‖ < 2 := by
    have ht := dist_triangle w v 0
    rw [dist_zero_right, dist_zero_right, dist_comm w v] at ht
    have hd : dist v w < 1 := hdist.trans_le (min_le_left _ _)
    linarith
  obtain ⟨F, hE, hcusp, hvalue, hsum⟩ := smoothAllCuspidalFormSet_value_and_norm hN hw
  have hMass0 : 0 ≤ ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hEnergy0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
    integral_nonneg (PeriodizationEnergy.energy_nonneg _)
  have hMass4 : (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 := by
    nlinarith [norm_nonneg w]
  have hEnergy4 : (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4 := by
    nlinarith [norm_nonneg w]
  refine ⟨(surfaceEnergyEmbedding hN).j w, ⟨F, hvalue, hcusp, hMass4, hE, hEnergy4⟩, ?_⟩
  have hd : dist ((surfaceEnergyEmbedding hN).j v) ((surfaceEnergyEmbedding hN).j w) ≤ dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (surfaceEnergyEmbedding hN).norm_le (v - w)
  exact ((hd.trans_lt hdist).trans_le (min_le_right _ _)).trans (by linarith)

/-- The original form inclusion is compact on the unit ball of the genuine all-cuspidal smooth
form closure. -/
theorem isCompact_closure_allCuspidalForm_unitBall_image {N : ℕ} (hN : 0 < N) :
    IsCompact (closure ((surfaceEnergyEmbedding hN).j ''
      {v | v ∈ allCuspidalFormClosure hN ∧ ‖v‖ ≤ 1})) := by
  have hc := isCompact_closure_allCuspidalSurfaceFamily hN
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 4)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · rintro _ ⟨v, ⟨hv, hn⟩, rfl⟩
    exact form_unitBall_value_mem_compact_closure hN hv hn
  · exact isClosed_closure

end

end Erdos287.SpectralGap
