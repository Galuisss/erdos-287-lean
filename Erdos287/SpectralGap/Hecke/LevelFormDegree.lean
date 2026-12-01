module

public import Erdos287.SpectralGap.Hecke.LevelForm
public import Erdos287.SpectralGap.Hecke.LevelDegree

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma formLift_norm_sq_of_heightCover {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : HasHeightCover N F.val) (v : SurfaceFormDomain hN)
    (hv : (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F) :
    ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ := exists_denominator_of_heightCover hN F hc
  obtain ⟨_hE, w, hw, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hN F hχ ha hχcut hχcover
  have he : v = w := (surfaceEnergyEmbedding hN).injective (hv.trans hw.symm)
  rwa [he]

lemma coreLevelFormValue_norm_sq_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    ‖coreLevelFormValue hN hM hNM x‖ ^ 2 = (levelDegree N M : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hN x
  let G := smoothLevelPullback hNM hM F
  have hcover : HasHeightCover M G.val := heightCover_change_level hM (coreSmooth_heightCover hN x)
  have hv := (coreLevelFormValue_spec hN hM hNM x).1
  rw [← FormJet.coreSmooth_embedding hN x, levelPullback_smooth hNM hM F] at hv
  have hn := formLift_norm_sq_of_heightCover hM G hcover (coreLevelFormValue hN hM hNM x) hv
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hmassN := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hm := invariant_integral_level_eq_degree hNM hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hmassN
  have he := invariant_integral_level_eq_degree hNM hM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z))
    (FormJet.coreSmooth_energy hN x)
  have hx := FormJet.coreSmooth_norm_sq hN x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  change ‖coreLevelFormValue hN hM hNM x‖ ^ 2 =
    (∫ z in congruenceDomain M, ‖F.val z‖ ^ 2) +
      ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z at hn
  rw [hn, hm, he, hx]
  ring

/-- The completed original Dirichlet form has exactly the same finite-cover degree scaling
as the original quotient-area `L²` norm. -/
theorem levelFormPullback_norm_sq_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    ‖levelFormPullback hN hM hNM v‖ ^ 2 = (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((levelFormPullback hN hM hNM).continuous.norm.pow 2)
      ((continuous_norm.pow 2).const_mul (levelDegree N M : ℝ))
  · intro x
    change ‖(coreLevelForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hN)‖ ^ 2 = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact coreLevelFormValue_norm_sq_eq hN hM hNM x

theorem levelPullback_injective {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) :
    Function.Injective (levelPullback hNM hM) := by
  intro u v he
  apply sub_eq_zero.mp
  have hz : levelPullback hNM hM (u - v) = 0 := by rw [map_sub, he, sub_self]
  have hn := levelPullback_norm_sq_eq hNM hM (u - v)
  rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hn
  have hd : (0 : ℝ) < levelDegree N M := by exact_mod_cast levelDegree_pos N M hM
  have hsq : ‖u - v‖ ^ 2 = 0 := (mul_eq_zero.mp hn.symm).resolve_left hd.ne'
  have hnorm : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact norm_eq_zero.mp hnorm

end

end Erdos287.SpectralGap.Hecke
