module

public import Erdos287.SpectralResolution.Bounded

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

namespace BoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]

/-- Pointwise product of bounded Borel functions. -/
def mul (f g : BoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := f t * g t
  measurable := f.measurable.mul g.measurable
  bound := f.bound * g.bound
  norm_le t := by
    rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (f.norm_le t) (g.norm_le t) (norm_nonneg _) f.bound.property

theorem memLp_top (f : BoundedBorelFunction K) (μ : Measure K) : MemLp f ∞ μ :=
  memLp_top_of_bound f.measurable.aestronglyMeasurable f.bound
    (Filter.Eventually.of_forall f.norm_le)

end BoundedBorelFunction

section Multiplier
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

/-- The actual scalar `L²` multiplication operator for a bounded Borel function. -/
def boundedMultiplier (f : BoundedBorelFunction K) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 ((f.memLp_top μ).toLp f)

theorem boundedMultiplier_coeFn (f : BoundedBorelFunction K) (g : Lp ℝ 2 μ) :
    boundedMultiplier μ f g =ᵐ[μ] fun t => f t * g t := by
  have hh := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((f.memLp_top μ).toLp f) g
  filter_upwards [hh, (f.memLp_top μ).coeFn_toLp] with t ht hf
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 ((f.memLp_top μ).toLp f) g) t = _
  simpa only [hf, ContinuousLinearMap.mul_apply'] using ht

theorem boundedMultiplier_continuous (f : BoundedBorelFunction K) (g : C(K, ℝ)) :
    boundedMultiplier μ f (ContinuousMap.toLp 2 μ ℝ g) =
      continuousMultiplier μ g ((f.memLp μ).toLp f) := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ f (ContinuousMap.toLp 2 μ ℝ g),
    continuousMultiplier_coeFn μ g ((f.memLp μ).toLp f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g,
    (f.memLp μ).coeFn_toLp] with t ht hg hgc hfc
  rw [ht, hg, hgc, hfc, mul_comm]

theorem boundedMultiplier_toLp (f g : BoundedBorelFunction K) :
    boundedMultiplier μ f ((g.memLp μ).toLp g) = ((f.mul g).memLp μ).toLp (f.mul g) := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ f ((g.memLp μ).toLp g),
    (g.memLp μ).coeFn_toLp, ((f.mul g).memLp μ).coeFn_toLp] with t ht hg hfg
  rw [ht, hg, hfg]
  rfl

end Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dominatingOrbit_cfc (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hgu : scalarMeasure R hR (cfcHom hR g u) ≤ ν) :
    dominatingOrbit R hR (cfcHom hR g u) hgu =
      ((cfcHom hR g).restrictScalars ℝ).comp (dominatingOrbit R hR u hu) := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (cfcHom hR g u) hgu : Lp ℝ 2 ν → H) =
      (fun f => cfcHom hR g (dominatingOrbit R hR u hu f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (cfcHom hR g u) hgu).continuous
    · exact (cfcHom hR g).continuous.comp (dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      have hm : cfcHom hR f * cfcHom hR g = cfcHom hR g * cfcHom hR f := by
        rw [← map_mul, ← map_mul, mul_comm]
      exact congrArg (fun T : H →L[ℂ] H => T u) hm
  exact congrFun heq

theorem boundedBorelCalculus_cfc_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (g : C(spectrum ℝ R, ℝ)) (u : H) :
    boundedBorelCalculus R hR f (cfcHom hR g u) =
      cfcHom hR g (boundedBorelCalculus R hR f u) := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (cfcHom hR g u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hgu : scalarMeasure R hR (cfcHom hR g u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_cfc R hR u g hu hgu)
  simp only [ContinuousLinearMap.comp_apply, dominatingOrbit_bounded] at he
  exact he

/-- Bounded Borel functional calculus is pointwise multiplication in every cyclic representation. -/
theorem cyclicIsometry_boundedMultiplier (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : BoundedBorelFunction (spectrum ℝ R)) (g : Lp ℝ 2 (scalarMeasure R hR u)) :
    cyclicIsometry R hR u (boundedMultiplier (scalarMeasure R hR u) f g) =
      boundedBorelCalculus R hR f (cyclicIsometry R hR u g) := by
  have heq : (fun g : Lp ℝ 2 (scalarMeasure R hR u) =>
      cyclicIsometry R hR u (boundedMultiplier (scalarMeasure R hR u) f g)) =
      (fun g => boundedBorelCalculus R hR f (cyclicIsometry R hR u g)) := by
    apply (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (p := 2) (by norm_num)).equalizer
    · exact (cyclicIsometry R hR u).continuous.comp (boundedMultiplier _ f).continuous
    · exact (boundedBorelCalculus R hR f).continuous.comp (cyclicIsometry R hR u).continuous
    · funext g
      simp only [Function.comp_apply, boundedMultiplier_continuous,
        cyclicIsometry_multiplier, cyclicIsometry_continuous]
      exact (boundedBorelCalculus_cfc_apply R hR f g u).symm
  exact congrFun heq g

/-- Multiplicativity of the constructed bounded Borel functional calculus. -/
theorem boundedBorelCalculus_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) :
    boundedBorelCalculus R hR (f.mul g) = boundedBorelCalculus R hR f * boundedBorelCalculus R hR g := by
  ext u
  have hi := cyclicIsometry_boundedMultiplier R hR u f ((g.memLp _).toLp g)
  rw [boundedMultiplier_toLp] at hi
  exact hi

end Erdos287.SpectralResolution
