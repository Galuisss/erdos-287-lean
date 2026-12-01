module

public import Erdos287.SpectralResolution.Composition

/-! The genuine scalar spectral measure of a Borel multiplier is the pushforward measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realScalarMeasure_boundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    realScalarMeasure (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f) u =
      (scalarMeasure R hR u).map f := by
  let M := boundedBorelCalculus R hR f
  let hM := boundedBorelCalculus_isSelfAdjoint R hR f
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let gI : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ) :=
    g.toContinuousMap.restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ))
  have hcfc : cfc g M = boundedBorelCalculus R hR (f.pullbackContinuous gI) := by
    rw [cfc_apply g M hM g.continuous.continuousOn]
    change cfcHom hM (gI.comp (borelSpectrumInclusion R hR f)) = _
    exact (boundedBorelCalculus_continuous_comp R hR f gI).symm
  rw [integral_realScalarMeasure _ _ u g g.continuous, hcfc,
    integral_map_of_stronglyMeasurable (f := g) f.measurable g.continuous.stronglyMeasurable]
  exact boundedBorelCalculus_re_inner R hR (f.pullbackContinuous gI) u

end Erdos287.SpectralResolution
