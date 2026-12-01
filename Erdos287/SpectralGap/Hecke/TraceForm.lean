module

public import Erdos287.SpectralGap.Hecke.TracePairing
public import Erdos287.SpectralGap.Hecke.LevelFormDegree

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport TauCetiPort.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma formLift_jet_of_heightCover {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : HasHeightCover N F.val)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (v : SurfaceFormDomain hN) (hv : (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F) :
    FormJet.completionJet hN v = FormJet.jet F hE := by
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ := exists_denominator_of_heightCover hN F hc
  obtain ⟨_hE, w, hw, hjet, _hn⟩ := exists_formLift_of_periodic_denominator hN F hχ ha hχcut hχcover
  have he : v = w := (surfaceEnergyEmbedding hN).injective (hv.trans hw.symm)
  rw [he]
  exact hjet

lemma trace_heightCover {N M : ℕ} (hNM : N ∣ M) {F : UpperHalfPlane → ℂ}
    (hF : HasHeightCover M F) : HasHeightCover N (relativeTrace N M F) := by
  obtain ⟨a, A, ha, hc⟩ := hF
  refine ⟨a, A, ha, fun z hz => ?_⟩
  have hex : ∃ q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz
    simp only [relativeTrace, hn, tsum_zero]
  obtain ⟨q, hq⟩ := hex
  obtain ⟨δ, hδ⟩ := hc _ hq
  let δM := gammaEffectiveProjection M δ
  let δN : effectiveGamma0 N := ⟨δM.val, effectiveGamma0_level_mono hNM δM.property⟩
  let g : effectiveGamma0 N := δN * q.out⁻¹
  obtain ⟨η, hη⟩ := gammaEffectiveProjection_surjective N g
  have he : η.val • z = δ.val • ((q.out : effectiveModular)⁻¹ • z) := by
    calc
      _ = (gammaEffectiveProjection N η) • z := (gammaEffectiveProjection_smul η z).symm
      _ = g • z := congrArg (fun h : effectiveGamma0 N => h • z) hη
      _ = δM • ((q.out : effectiveModular)⁻¹ • z) := by
        change (δM.val * (q.out : effectiveModular)⁻¹) • z = _
        rw [mul_smul]
        rfl
      _ = _ := gammaEffectiveProjection_smul δ _
  exact ⟨η, he ▸ hδ⟩

theorem exists_coreTraceForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) :
    ∃ v : SurfaceFormDomain hN,
      (surfaceEnergyEmbedding hN).j v = (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) ∧
      ‖v‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hM x
  let G := smoothLevelTrace hNM hM F
  have hc : HasHeightCover N G.val := trace_heightCover hNM (coreSmooth_heightCover hM x)
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ := exists_denominator_of_heightCover hN G hc
  obtain ⟨hE, v, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hN G hχ ha hχcut hχcover
  have hv : (surfaceEnergyEmbedding hN).j v =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) := by
    exact hj.trans ((levelPullback_adjoint_smooth hNM hM F).symm.trans
      (congrArg (levelPullback hNM hM).adjoint (FormJet.coreSmooth_embedding hM x)))
  refine ⟨v, hv, ?_⟩
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hm := (relativeTrace_mass_bound hNM hM F).2
  have he := (smoothLevelTrace_energy_bound hNM hM F (FormJet.coreSmooth_energy hM x)).2
  have hx := FormJet.coreSmooth_norm_sq hM x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  calc
    _ = (∫ z in congruenceDomain N, ‖G.val z‖ ^ 2) +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy G.val z := hn
    _ ≤ (levelDegree N M : ℝ) * (∫ z in congruenceDomain M, ‖F.val z‖ ^ 2) +
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z :=
      add_le_add hm he
    _ = _ := by rw [hx]; ring

def coreTraceFormValue {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) : SurfaceFormDomain hN :=
  (exists_coreTraceForm hN hM hNM x).choose

lemma coreTraceFormValue_spec {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) :
    (surfaceEnergyEmbedding hN).j (coreTraceFormValue hN hM hNM x) =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) ∧
      ‖coreTraceFormValue hN hM hNM x‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖x‖ ^ 2 :=
  (exists_coreTraceForm hN hM hNM x).choose_spec

def coreTraceFormLinear {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hM).FormCore →ₗ[ℂ] SurfaceFormDomain hN where
  toFun := coreTraceFormValue hN hM hNM
  map_add' x y := by
    apply (surfaceEnergyEmbedding hN).injective
    simp only [map_add, (coreTraceFormValue_spec hN hM hNM _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding hN).injective
    simp only [map_smul, RingHom.id_apply, (coreTraceFormValue_spec hN hM hNM _).1]

def coreTraceForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hM).FormCore →L[ℂ] SurfaceFormDomain hN := by
  let C := (levelDegree N M : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact (coreTraceFormLinear hN hM hNM).mkContinuous (Real.sqrt C) (fun x => by
    change ‖coreTraceFormValue hN hM hNM x‖ ≤ Real.sqrt C * ‖x‖
    have hs := (coreTraceFormValue_spec hN hM hNM x).2
    have hsq := Real.sq_sqrt hC
    have hp : (Real.sqrt C * ‖x‖) ^ 2 = C * ‖x‖ ^ 2 := by rw [mul_pow, hsq]
    nlinarith [norm_nonneg (coreTraceFormValue hN hM hNM x),
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)])

/-- The actual finite relative trace on the original completed Friedrichs form domains. -/
def levelFormTrace {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    SurfaceFormDomain hM →L[ℂ] SurfaceFormDomain hN := (coreTraceForm hN hM hNM).fromCompletion

theorem levelFormTrace_value {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hM) :
    (surfaceEnergyEmbedding hN).j (levelFormTrace hN hM hNM v) =
      (levelPullback hNM hM).adjoint ((surfaceEnergyEmbedding hM).j v) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (levelFormTrace hN hM hNM).continuous)
      ((levelPullback hNM hM).adjoint.continuous.comp (surfaceEnergyEmbedding hM).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding hN).j ((coreTraceForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hM)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding hN).j (coreTraceFormValue hN hM hNM x) =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).inclusion (x : SurfaceFormDomain hM))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreTraceFormValue_spec hN hM hNM x).1

end

end Erdos287.SpectralGap.Hecke
