module

public import Erdos287.SpectralGap.Hecke.LevelEnergy
public import Erdos287.SpectralGap.Hecke.CompactCover
public import Erdos287.MaassPoincare.CuspTransport.NormalizedSeed

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem exists_coreLevelFormPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    ∃ v : SurfaceFormDomain hM,
      (surfaceEnergyEmbedding hM).j v = levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) ∧
      ‖v‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hN x
  let G := smoothLevelPullback hNM hM F
  have hcover : HasHeightCover M G.val := heightCover_change_level hM (coreSmooth_heightCover hN x)
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ :=
    exists_denominator_of_heightCover hM G hcover
  obtain ⟨hE, v, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hM G hχ ha hχcut hχcover
  have hvalue : (surfaceEnergyEmbedding hM).j v =
      levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) := by
    rw [hj, ← levelPullback_smooth hNM hM F, FormJet.coreSmooth_embedding]
  refine ⟨v, hvalue, ?_⟩
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hmass := smoothLevelPullback_mass_bound hNM hM F
  have henergy := (smoothLevelPullback_energy_bound hNM hM F (FormJet.coreSmooth_energy hN x)).2
  have hx := FormJet.coreSmooth_norm_sq hN x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  calc
    _ = (∫ z in congruenceDomain M, ‖G.val z‖ ^ 2) +
        ∫ z in congruenceDomain M, PeriodizationEnergy.energy G.val z := hn
    _ ≤ (Nat.card (CongruenceCoset M) : ℝ) * (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) +
        (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      add_le_add hmass henergy
    _ = _ := by rw [hx]; ring

def coreLevelFormValue {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) : SurfaceFormDomain hM :=
  (exists_coreLevelFormPullback hN hM hNM x).choose

lemma coreLevelFormValue_spec {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    (surfaceEnergyEmbedding hM).j (coreLevelFormValue hN hM hNM x) =
      levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) ∧
      ‖coreLevelFormValue hN hM hNM x‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖x‖ ^ 2 :=
  (exists_coreLevelFormPullback hN hM hNM x).choose_spec

def coreLevelFormLinear {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hN).FormCore →ₗ[ℂ] SurfaceFormDomain hM where
  toFun := coreLevelFormValue hN hM hNM
  map_add' x y := by
    apply (surfaceEnergyEmbedding hM).injective
    simp only [map_add, (coreLevelFormValue_spec hN hM hNM _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding hM).injective
    simp only [map_smul, RingHom.id_apply, (coreLevelFormValue_spec hN hM hNM _).1]

def coreLevelForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hN).FormCore →L[ℂ] SurfaceFormDomain hM := by
  let C := (Nat.card (CongruenceCoset M) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact (coreLevelFormLinear hN hM hNM).mkContinuous (Real.sqrt C) (fun x => by
    change ‖coreLevelFormValue hN hM hNM x‖ ≤ Real.sqrt C * ‖x‖
    have hs := (coreLevelFormValue_spec hN hM hNM x).2
    have hsq := Real.sq_sqrt hC
    have hp : (Real.sqrt C * ‖x‖) ^ 2 = C * ‖x‖ ^ 2 := by rw [mul_pow, hsq]
    nlinarith [norm_nonneg (coreLevelFormValue hN hM hNM x),
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)])

/-- The actual finite-level pullback extends boundedly between the original completed
Friedrichs form domains. -/
def levelFormPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    SurfaceFormDomain hN →L[ℂ] SurfaceFormDomain hM :=
  (coreLevelForm hN hM hNM).fromCompletion

theorem levelFormPullback_value {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hM).j (levelFormPullback hN hM hNM v) =
      levelPullback hNM hM ((surfaceEnergyEmbedding hN).j v) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hM).j.continuous.comp
      (levelFormPullback hN hM hNM).continuous)
      ((levelPullback hNM hM).continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding hM).j
      ((coreLevelForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hN)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding hM).j (coreLevelFormValue hN hM hNM x) =
      levelPullback hNM hM ((surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreLevelFormValue_spec hN hM hNM x).1

end

end Erdos287.SpectralGap.Hecke
