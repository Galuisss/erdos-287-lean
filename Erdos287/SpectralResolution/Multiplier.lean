module

public import Erdos287.SpectralResolution.PVM
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

section Multiplier
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

/-- Multiplication by a continuous function on scalar `L²`. -/
def continuousMultiplier (g : C(K, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (ContinuousMap.toLp ∞ μ ℝ g)

theorem continuousMultiplier_coeFn (g : C(K, ℝ)) (f : Lp ℝ 2 μ) :
    continuousMultiplier μ g f =ᵐ[μ] fun t => g t * f t := by
  have hh := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ μ ℝ g) f
  filter_upwards [hh, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) μ g] with t ht hg
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (ContinuousMap.toLp ∞ μ ℝ g) f) t = _
  simpa only [hg, ContinuousLinearMap.mul_apply'] using ht

@[simp] theorem continuousMultiplier_continuous (g f : C(K, ℝ)) :
    continuousMultiplier μ g (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ (g * f) := by
  apply Lp.ext
  filter_upwards [continuousMultiplier_coeFn μ g (ContinuousMap.toLp 2 μ ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (g * f)] with t ht hf hgf
  simpa only [hf, hgf, ContinuousMap.mul_apply] using ht

end Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous functional calculus acts by pointwise multiplication in a cyclic representation. -/
theorem cyclicIsometry_multiplier (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) (f : Lp ℝ 2 (scalarMeasure R hR u)) :
    cyclicIsometry R hR u (continuousMultiplier (scalarMeasure R hR u) g f) =
      cfcHom hR g (cyclicIsometry R hR u f) := by
  have heq : (fun f : Lp ℝ 2 (scalarMeasure R hR u) =>
      cyclicIsometry R hR u (continuousMultiplier (scalarMeasure R hR u) g f)) =
      (fun f => cfcHom hR g (cyclicIsometry R hR u f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (p := 2) (by norm_num)).equalizer
    · exact (cyclicIsometry R hR u).continuous.comp (continuousMultiplier _ g).continuous
    · exact (cfcHom hR g).continuous.comp (cyclicIsometry R hR u).continuous
    · funext f
      simp only [Function.comp_apply, continuousMultiplier_continuous, cyclicIsometry_continuous,
        map_mul, mul_apply_eq_comp]
  exact congrFun heq f

/-- The projection at zero is zero whenever the self-adjoint operator is injective. -/
theorem realProjection_singleton_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) : realProjection R hR {0} (measurableSet_singleton 0) = 0 := by
  ext u
  apply hinj
  rw [zero_apply, map_zero]
  let s : Set (spectrum ℝ R) := Subtype.val ⁻¹' {0}
  have hs : MeasurableSet s := (measurableSet_singleton 0).preimage measurable_subtype_coe
  let indLp := indicatorConstLp (μ := scalarMeasure R hR u) 2 hs (measure_ne_top _ _) (1 : ℝ)
  let g : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  have hm : continuousMultiplier (scalarMeasure R hR u) g indLp = 0 := by
    apply Lp.ext
    filter_upwards [continuousMultiplier_coeFn (scalarMeasure R hR u) g indLp,
      (indicatorConstLp_coeFn (μ := scalarMeasure R hR u) (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ))),
      (Lp.coeFn_zero ℝ 2 (scalarMeasure R hR u))] with t ht hti hz
    rw [ht, hz]
    change (t : ℝ) * indLp t = _
    rw [show indLp t = s.indicator (fun _ => (1 : ℝ)) t from hti]
    by_cases ht0 : (t : ℝ) = 0
    · simp [ht0]
    · simp [Set.indicator_of_notMem (show t ∉ s from ht0)]
  have hi := cyclicIsometry_multiplier R hR u g indLp
  rw [hm, map_zero] at hi
  have hg : cfcHom hR g = R := cfcHom_id hR
  rw [hg] at hi
  exact hi.symm

theorem realScalarMeasure_singleton_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H) : realScalarMeasure R hR u {0} = 0 := by
  apply (measureReal_eq_zero_iff).mp
  have hi := congrArg Complex.re (realProjection_inner R hR {0} (measurableSet_singleton 0) u)
  simpa only [realProjection_singleton_zero R hR hinj, zero_apply, inner_zero_right,
    Complex.zero_re, Complex.ofReal_re] using hi.symm

end Erdos287.SpectralResolution
