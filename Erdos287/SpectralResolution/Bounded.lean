module

public import Erdos287.SpectralResolution.Unbounded

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

/-- A bounded real Borel function, with a specified finite uniform bound. -/
structure BoundedBorelFunction (K : Type*) [MeasurableSpace K] where
  toFun : K → ℝ
  measurable : Measurable toFun
  bound : ℝ≥0
  norm_le : ∀ t, ‖toFun t‖ ≤ bound

namespace BoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]
instance : CoeFun (BoundedBorelFunction K) (fun _ => K → ℝ) := ⟨toFun⟩

theorem memLp (f : BoundedBorelFunction K) (μ : Measure K) [IsFiniteMeasure μ] : MemLp f 2 μ :=
  (memLp_top_of_bound f.measurable.aestronglyMeasurable f.bound
    (Filter.Eventually.of_forall f.norm_le)).mono_exponent (by simp)

end BoundedBorelFunction

section Inclusion
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem measureInclusion_toLp (hμν : μ ≤ ν) (f : K → ℝ) (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    measureInclusion hμν (hfν.toLp f) = hfμ.toLp f := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans
    ((hfν.coeFn_toLp.filter_mono (ae_mono hμν)).trans hfμ.coeFn_toLp.symm)

end Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral integral of a bounded real Borel function acting on a vector. -/
def boundedBorelValue (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) : H :=
  cyclicIsometry R hR u ((f.memLp (scalarMeasure R hR u)).toLp f)

theorem dominatingOrbit_bounded (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν) :
    dominatingOrbit R hR u hu ((f.memLp ν).toLp f) = boundedBorelValue R hR f u := by
  unfold dominatingOrbit boundedBorelValue
  rw [ContinuousLinearMap.comp_apply, measureInclusion_toLp hu f (f.memLp _) (f.memLp _)]
  rfl

theorem boundedBorelValue_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u v : H) :
    boundedBorelValue R hR f (u + v) = boundedBorelValue R hR f u + boundedBorelValue R hR f v := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR v + scalarMeasure R hR (u + v)
  have hu : scalarMeasure R hR u ≤ ν := le_trans (le_add_of_nonneg_right (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have hv : scalarMeasure R hR v ≤ ν := le_trans (le_add_of_nonneg_left (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have huv : scalarMeasure R hR (u + v) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_add R hR u v hu hv huv)
  simpa only [dominatingOrbit_bounded, add_apply] using he

theorem boundedBorelValue_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (a : ℂ) (u : H) :
    boundedBorelValue R hR f (a • u) = a • boundedBorelValue R hR f u := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (a • u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hau : scalarMeasure R hR (a • u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_smul R hR a u hu hau)
  simpa only [dominatingOrbit_bounded, smul_apply] using he

theorem boundedBorelValue_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖boundedBorelValue R hR f u‖ ≤ (f.bound : ℝ) * ‖u‖ := by
  have hn := cyclicIsometry_norm_sq R hR u f (f.memLp (scalarMeasure R hR u))
  have hi : (∫ t, f t ^ 2 ∂scalarMeasure R hR u) ≤
      ∫ _ : spectrum ℝ R, (f.bound : ℝ) ^ 2 ∂scalarMeasure R hR u := by
    apply integral_mono (f.memLp _).integrable_sq (integrable_const _)
    intro t
    have hb := f.norm_le t
    have hb0 : (0 : ℝ) ≤ f.bound := f.bound.property
    rw [Real.norm_eq_abs] at hb
    calc
      (f t) ^ 2 = |f t| ^ 2 := (sq_abs _).symm
      _ ≤ (f.bound : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hb0).mpr hb
  rw [integral_const, smul_eq_mul, scalarMeasure_mass] at hi
  change ‖boundedBorelValue R hR f u‖ ^ 2 = _ at hn
  have hb0 : (0 : ℝ) ≤ f.bound := f.bound.property
  nlinarith [norm_nonneg (boundedBorelValue R hR f u), norm_nonneg u,
    mul_nonneg hb0 (norm_nonneg u)]

/-- The bounded Borel functional calculus constructed from scalar `L²` spectral integrals. -/
def boundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := boundedBorelValue R hR f
      map_add' := boundedBorelValue_add R hR f
      map_smul' := boundedBorelValue_smul R hR f }
    f.bound (boundedBorelValue_norm_le R hR f)

@[simp] theorem boundedBorelCalculus_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f u = boundedBorelValue R hR f u := rfl

theorem boundedBorelCalculus_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : IsSelfAdjoint (boundedBorelCalculus R hR f) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let ν := scalarMeasure R hR u + scalarMeasure R hR v
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hv : scalarMeasure R hR v ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have hi := dominatingOrbit_inner R hR u v hu hv ((f.memLp ν).toLp f)
  change inner ℂ (boundedBorelValue R hR f u) v = inner ℂ u (boundedBorelValue R hR f v)
  simpa only [dominatingOrbit_bounded] using hi

theorem boundedBorelCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    (inner ℂ u (boundedBorelCalculus R hR f u)).re = ∫ t, f t ∂scalarMeasure R hR u := by
  change (inner ℂ u (cyclicIsometry R hR u ((f.memLp _).toLp f))).re = _
  rw [cyclicIsometry_re_inner]
  exact integral_congr_ae (f.memLp _).coeFn_toLp

theorem boundedBorelCalculus_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    inner ℂ u (boundedBorelCalculus R hR f u) = (∫ t, f t ∂scalarMeasure R hR u : ℝ) := by
  apply Complex.ext
  · exact boundedBorelCalculus_re_inner R hR f u
  · exact (boundedBorelCalculus_isSelfAdjoint R hR f).isSymmetric.im_inner_self_apply u

theorem boundedBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖boundedBorelCalculus R hR f u‖ ^ 2 = ∫ t, f t ^ 2 ∂scalarMeasure R hR u :=
  cyclicIsometry_norm_sq R hR u f (f.memLp _)

namespace BoundedBorelFunction

/-- A continuous function on a compact space, viewed as a bounded Borel function. -/
def ofContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : C(K, ℝ)) : BoundedBorelFunction K where
  toFun := f
  measurable := f.continuous.measurable
  bound := ‖f‖₊
  norm_le := f.norm_coe_le_norm

/-- The Borel indicator of a measurable set. -/
def indicator {K : Type*} [MeasurableSpace K] (s : Set K) (hs : MeasurableSet s) :
    BoundedBorelFunction K where
  toFun := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  bound := 1
  norm_le t := by
    by_cases ht : t ∈ s <;> simp [Set.indicator, ht]

end BoundedBorelFunction

theorem boundedBorelCalculus_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℝ)) :
    boundedBorelCalculus R hR (.ofContinuous f) = cfcHom hR f := by
  ext u
  have he : ((BoundedBorelFunction.ofContinuous f).memLp (scalarMeasure R hR u)).toLp
      (BoundedBorelFunction.ofContinuous f) = ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f := by
    apply Lp.ext
    exact ((BoundedBorelFunction.ofContinuous f).memLp _).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) f).symm
  change cyclicIsometry R hR u _ = _
  rw [he, cyclicIsometry_continuous]

theorem boundedBorelCalculus_indicator (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    boundedBorelCalculus R hR (.indicator s hs) = spectralProjection R hR s hs := by
  ext u
  rfl

end Erdos287.SpectralResolution
