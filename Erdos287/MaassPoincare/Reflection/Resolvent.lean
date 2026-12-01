module

public import Erdos287.MaassPoincare.Reflection.Core
public import Erdos287.KuznetsovRadial.SpectralPackets

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (hN : 0 < N)

lemma inclusion_adjoint_reflection (f : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hN).j.adjoint (unitary N f) =
      formReflection hN ((surfaceEnergyEmbedding hN).j.adjoint f) := by
  apply ext_inner_right ℂ
  intro q
  calc
    _ = inner ℂ (unitary N f) ((surfaceEnergyEmbedding hN).j q) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ f (unitary N ((surfaceEnergyEmbedding hN).j q)) := by
      simpa only [unitary_symm] using (unitary N).inner_map_eq_flip f ((surfaceEnergyEmbedding hN).j q)
    _ = inner ℂ f ((surfaceEnergyEmbedding hN).j (formReflection hN q)) := by
      rw [formReflection_value]
    _ = inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint f) (formReflection hN q) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := (formReflection_inner_left hN _ _).symm

/-- The genuine geometric reflection commutes with the original Friedrichs resolvent. -/
lemma surfaceResolvent_reflection (f : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hN (unitary N f) = unitary N (surfaceResolvent hN f) := by
  change (surfaceEnergyEmbedding hN).j ((surfaceEnergyEmbedding hN).j.adjoint (unitary N f)) = _
  rw [inclusion_adjoint_reflection, formReflection_value]
  rfl

lemma reflection_mem_surfaceLaplacian_domain (f : (surfaceLaplacian hN).domain) :
    unitary N f.val ∈ (surfaceLaplacian hN).domain := by
  change ∃ g, surfaceResolvent hN g = unitary N f.val
  obtain ⟨g, hg⟩ := f.property
  exact ⟨unitary N g, (surfaceResolvent_reflection hN g).trans (congrArg (unitary N) hg)⟩

lemma surfaceLaplacian_reflection (f : (surfaceLaplacian hN).domain) :
    surfaceLaplacian hN ⟨unitary N f.val, reflection_mem_surfaceLaplacian_domain hN f⟩ =
      unitary N (surfaceLaplacian hN f) := by
  rcases f with ⟨f, g, rfl⟩
  have he : (⟨unitary N (surfaceResolvent hN g),
      reflection_mem_surfaceLaplacian_domain hN ⟨surfaceResolvent hN g, ⟨g, rfl⟩⟩⟩ :
        (surfaceLaplacian hN).domain) =
      ⟨surfaceResolvent hN (unitary N g), ⟨unitary N g, rfl⟩⟩ :=
    Subtype.ext (surfaceResolvent_reflection hN g).symm
  calc
    _ = surfaceLaplacian hN ⟨surfaceResolvent hN (unitary N g), ⟨unitary N g, rfl⟩⟩ :=
      congrArg (fun q : (surfaceLaplacian hN).domain => surfaceLaplacian hN q) he
    _ = unitary N g - surfaceResolvent hN (unitary N g) :=
      (surfaceEnergyEmbedding hN).operator_resolvent _
    _ = unitary N (g - surfaceResolvent hN g) := by
      rw [map_sub, surfaceResolvent_reflection]
    _ = _ := congrArg (unitary N) ((surfaceEnergyEmbedding hN).operator_resolvent g).symm

lemma surfaceResolvent_commute_operator : Commute (surfaceResolvent hN) (operator N) := by
  apply ContinuousLinearMap.ext
  intro f
  exact surfaceResolvent_reflection hN f

lemma surfaceBorelCalculus_reflection (b : SpectralResolution.BoundedBorelFunction ℝ)
    (f : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN b (unitary N f) = unitary N (surfaceBorelCalculus hN b f) :=
  KuznetsovRadial.surfaceBorelCalculus_commuting hN (operator N)
    (surfaceResolvent_commute_operator hN) b f

/-- The full original surface PVM commutes with the linear geometric reflection. -/
lemma surfaceSpectralProjection_reflection (B : Set ℝ) (hB : MeasurableSet B)
    (f : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (unitary N f) = unitary N (surfaceSpectralProjection hN B hB f) :=
  KuznetsovRadial.surfaceSpectralProjection_commuting hN (operator N)
    (surfaceResolvent_commute_operator hN) B hB f

lemma surfaceSpectralMeasure_reflection (f : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN (unitary N f) = surfaceSpectralMeasure hN f := by
  apply Measure.ext
  intro B hB
  have hp := surfaceSpectralProjection_inner hN B hB (unitary N f)
  rw [surfaceSpectralProjection_reflection, (unitary N).inner_map_map,
    surfaceSpectralProjection_inner] at hp
  have he := Complex.ofReal_injective hp
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm

end

end Erdos287.MaassPoincare.Reflection
