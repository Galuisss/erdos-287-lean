module

public import Erdos287.SpectralResolution.SpectrumComplex

/-! Pointwise algebra and operator norm control for the constructed Borel calculus. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_linear (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g h : BoundedBorelFunction (spectrum ℝ R)) (a b : ℝ)
    (he : ∀ t, h t = a * f t + b * g t) :
    boundedBorelCalculus R hR h = a • boundedBorelCalculus R hR f + b • boundedBorelCalculus R hR g := by
  ext u
  let F := (f.memLp (scalarMeasure R hR u)).toLp f
  let G := (g.memLp (scalarMeasure R hR u)).toLp g
  let Q := (h.memLp (scalarMeasure R hR u)).toLp h
  have hq : Q = a • F + b • G := by
    apply Lp.ext
    filter_upwards [(h.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (f.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (g.memLp (scalarMeasure R hR u)).coeFn_toLp,
      Lp.coeFn_add (a • F) (b • G), Lp.coeFn_smul a F, Lp.coeFn_smul b G] with t hq hf hg hab ha hb
    change Q t = h t at hq
    change F t = f t at hf
    change G t = g t at hg
    rw [hq, hab]
    simp only [Pi.add_apply, ha, hb, Pi.smul_apply, hf, hg, smul_eq_mul, he]
  change cyclicIsometry R hR u Q = a • cyclicIsometry R hR u F + b • cyclicIsometry R hR u G
  rw [hq, map_add, map_smul, map_smul]

theorem boundedBorelCalculus_const (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (c : ℝ) (he : ∀ t, f t = c) :
    boundedBorelCalculus R hR f = c • (1 : H →L[ℂ] H) := by
  have hh : boundedBorelCalculus R hR f =
      boundedBorelCalculus R hR (.ofContinuous (ContinuousMap.const (spectrum ℝ R) c)) :=
    boundedBorelCalculus_congr R hR _ _ he
  rw [hh, boundedBorelCalculus_continuous]
  change cfcHom hR (algebraMap ℝ C(spectrum ℝ R, ℝ) c) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

theorem boundedBorelCalculus_operator_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    ‖boundedBorelCalculus R hR f‖ ≤ f.bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ f.bound.property
  intro u
  exact boundedBorelValue_norm_le R hR f u

namespace BoundedBorelFunction

def pullbackContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : BoundedBorelFunction K)
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) : BoundedBorelFunction K where
  toFun t := g ⟨f t, by
    have hh := f.norm_le t
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh⟩
  measurable := g.continuous.measurable.comp f.measurable.subtype_mk
  bound := ‖g‖₊
  norm_le t := g.norm_coe_le_norm _

end BoundedBorelFunction

def borelContinuousHom (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun g := boundedBorelCalculus R hR (f.pullbackContinuous g)
  map_zero' := by
    simpa only [zero_smul] using boundedBorelCalculus_const R hR (f.pullbackContinuous 0) 0 (fun _ => rfl)
  map_one' := by
    simpa only [one_smul] using boundedBorelCalculus_const R hR (f.pullbackContinuous 1) 1 (fun _ => rfl)
  map_add' g h := by
    simpa only [one_smul] using boundedBorelCalculus_linear R hR
      (f.pullbackContinuous g) (f.pullbackContinuous h) (f.pullbackContinuous (g + h)) 1 1
        (fun _ => by simp only [BoundedBorelFunction.pullbackContinuous, ContinuousMap.add_apply, one_mul])
  map_mul' g h := by
    rw [← boundedBorelCalculus_mul]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact boundedBorelCalculus_const R hR _ c (fun _ => by
      simp only [BoundedBorelFunction.pullbackContinuous, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one])
  map_star' g := by
    rw [star_trivial]
    exact (boundedBorelCalculus_isSelfAdjoint R hR _).star_eq.symm

theorem borelContinuousHom_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R))
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) : ‖borelContinuousHom R hR f g‖ ≤ ‖g‖ :=
  boundedBorelCalculus_operator_norm_le R hR (f.pullbackContinuous g)

theorem borelContinuousHom_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : Continuous (borelContinuousHom R hR f) := by
  have hh : ∀ g, ‖(borelContinuousHom R hR f).toLinearMap g‖ ≤ 1 * ‖g‖ := by
    intro g
    change ‖borelContinuousHom R hR f g‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using borelContinuousHom_norm_le R hR f g
  exact ((borelContinuousHom R hR f).toLinearMap.mkContinuous 1 hh).continuous

end Erdos287.SpectralResolution
