module

public import Erdos287.SpectralGap.Hecke.TraceEnergy

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare TauCetiPort.Hecke
open scoped Pointwise ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma relative_summand_integrable {N M : ℕ} (hNM : N ∣ M) (F : UpperHalfPlane → ℂ)
    (hI : IntegrableOn F (congruenceDomain M))
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) (q : EffectiveLevelIndex N M) :
    IntegrableOn (fun z => F ((q.out : effectiveModular)⁻¹ • z)) (congruenceDomain N) := by
  have hrel : IntegrableOn F (relativeDomain N M) :=
    ((relativeDomain_isFundamentalDomain hNM).integrableOn_iff
      (isFundamentalDomain_congruenceDomain M) hinv).mpr hI
  have hsub : (q.out : effectiveModular)⁻¹ • congruenceDomain N ⊆ relativeDomain N M :=
    Set.subset_iUnion (fun r : EffectiveLevelIndex N M => (r.out : effectiveModular)⁻¹ • congruenceDomain N) q
  have hm := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).restrict_image_emb
    (measurableEmbedding_const_smul _) (congruenceDomain N)
  rw [Set.image_smul] at hm
  exact (hm.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr (hrel.mono_set hsub)

/-- Exact complex trace pairing on the actual two finite-level fundamental domains. -/
theorem integral_relativeTrace_mul {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (F G : UpperHalfPlane → ℂ)
    (hF : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    (hG : ∀ (g : effectiveGamma0 N) z, G (g • z) = G z)
    (hI : IntegrableOn (fun z => F z * G z) (congruenceDomain M)) :
    (∫ z in congruenceDomain M, F z * G z) =
      ∫ z in congruenceDomain N, relativeTrace N M F z * G z := by
  have hinv (h : effectiveGamma0 M) (z : UpperHalfPlane) : F (h • z) * G (h • z) = F z * G z := by
    change F (h • z) * G ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z) = _
    rw [hF, hG]
  have hq (q : EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      F ((q.out : effectiveModular)⁻¹ • z) * G ((q.out : effectiveModular)⁻¹ • z) =
        F ((q.out : effectiveModular)⁻¹ • z) * G z := by
    change F ((q.out : effectiveModular)⁻¹ • z) * G (q.out⁻¹ • z) = _
    rw [hG]
  have hi (q : EffectiveLevelIndex N M) :
      IntegrableOn (fun z => F ((q.out : effectiveModular)⁻¹ • z) * G z) (congruenceDomain N) := by
    apply (relative_summand_integrable hNM (fun z => F z * G z) hI hinv q).congr
    filter_upwards [] with z
    exact hq q z
  rw [integral_relative_trace hNM _ hI hinv]
  simp_rw [hq]
  rw [← integral_finset_sum Finset.univ (fun q _ => hi q)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [relativeTrace, tsum_fintype, Finset.sum_mul]

/-- The Hilbert adjoint of the actual level pullback is precisely the genuine finite relative
trace on every original smooth vector. -/
theorem levelPullback_adjoint_smooth {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) :
    (levelPullback hNM hM).adjoint (smoothL2Embedding M F) =
      smoothL2Embedding N (smoothLevelTrace hNM hM F) := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have huM : MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM u).1
  have hI : IntegrableOn (fun z => F.val z * conj (surfaceL2Lift u z)) (congruenceDomain M) :=
    F.property.2.2.integrable_mul huM.star
  calc
    _ = ∫ z in congruenceDomain M, F.val z * conj (surfaceL2Lift u z) := by
      rw [surface_inner_eq_lift_integral]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u),
        ae_restrict_of_ae (surfaceL2Lift_smooth_ae F)] with z hu hF
      rw [hu, hF]
    _ = ∫ z in congruenceDomain N, relativeTrace N M F.val z * conj (surfaceL2Lift u z) :=
      integral_relativeTrace_mul hNM F.val (fun z => conj (surfaceL2Lift u z)) F.property.1
        (fun g z => congrArg conj (surfaceL2Lift_invariant u g z)) hI
    _ = _ := by
      rw [surface_inner_eq_lift_integral]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (surfaceL2Lift_smooth_ae (smoothLevelTrace hNM hM F))] with z hF
      rw [hF]
      rfl

end

end Erdos287.SpectralGap.Hecke
