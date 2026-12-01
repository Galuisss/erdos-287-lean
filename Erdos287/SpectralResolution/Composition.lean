module

public import Erdos287.SpectralResolution.BorelAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! Continuous functional calculus of a genuine bounded Borel spectral multiplier. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedBorelCalculus_spectrum_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) {r : ℝ}
    (hr : r ∈ spectrum ℝ (boundedBorelCalculus R hR f)) : |r| ≤ f.bound := by
  have hh := spectrum.norm_le_norm_mul_of_mem hr
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hn := boundedBorelCalculus_operator_norm_le R hR f
  rw [Real.norm_eq_abs] at hh
  have hmul := mul_le_mul_of_nonneg_left h1 (norm_nonneg (boundedBorelCalculus R hR f))
  nlinarith

def borelSpectrumInclusion (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    C(spectrum ℝ (boundedBorelCalculus R hR f), Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)) where
  toFun r := ⟨r.val, abs_le.mp (boundedBorelCalculus_spectrum_bound R hR f r.property)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem borelContinuousHom_eq_cfc (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    borelContinuousHom R hR f =
      (cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)).comp
        (ContinuousMap.compStarAlgHom' ℝ ℝ (borelSpectrumInclusion R hR f)) := by
  apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id
  · exact borelContinuousHom_continuous R hR f
  · exact (cfcHom_continuous (boundedBorelCalculus_isSelfAdjoint R hR f)).comp
      (borelSpectrumInclusion R hR f).continuous_precomp
  · change boundedBorelCalculus R hR
      (f.pullbackContinuous ((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) =
        cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)
          (((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ))).comp
            (borelSpectrumInclusion R hR f))
    have he : boundedBorelCalculus R hR
        (f.pullbackContinuous ((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) =
          boundedBorelCalculus R hR f := boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
    rw [he]
    change boundedBorelCalculus R hR f = cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)
      ((ContinuousMap.id ℝ).restrict (spectrum ℝ (boundedBorelCalculus R hR f)))
    exact (cfcHom_id _).symm

theorem boundedBorelCalculus_continuous_comp (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R))
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) :
    boundedBorelCalculus R hR (f.pullbackContinuous g) =
      cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f) (g.comp (borelSpectrumInclusion R hR f)) := by
  exact congrArg (fun φ => φ g) (borelContinuousHom_eq_cfc R hR f)

end Erdos287.SpectralResolution
