module

public import Erdos287.KuznetsovRadial.SpectralPackets

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace Erdos287.MaassPoincare.Conjugation

open SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real continuous functional calculus commutes with a bounded real-linear intertwiner. -/
lemma cfcHom_realLinear (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (T : H →L[ℝ] H)
    (hRT : ∀ u, R (T u) = T (R u)) (f : C(spectrum ℝ R, ℝ)) :
    ∀ u, cfcHom hR f (T u) = T (cfcHom hR f u) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro u
    have hc : ContinuousMap.const (spectrum ℝ R) r =
        algebraMap ℝ C(spectrum ℝ R, ℝ) r := rfl
    rw [hc, AlgHomClass.commutes]
    simpa using (T.map_smul r u).symm
  | id => simpa only [cfcHom_id] using hRT
  | star_id => simpa only [star_trivial, cfcHom_id] using hRT
  | add f g hf hg =>
    intro u
    simp only [map_add, add_apply, hf, hg]
  | mul f g hf hg =>
    intro u
    simp only [map_mul, mul_apply_eq_comp, hg, hf]
  | frequently f hf =>
    intro u
    have hc : IsClosed {g : C(spectrum ℝ R, ℝ) |
        cfcHom hR g (T u) = T (cfcHom hR g u)} :=
      isClosed_eq ((cfcHom_continuous hR).clm_apply continuous_const)
        (T.continuous.comp ((cfcHom_continuous hR).clm_apply continuous_const))
    exact hc.mem_of_frequently_of_tendsto (hf.mono fun g hg => hg u) Filter.tendsto_id

lemma dominatingOrbit_realLinear (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℝ] H) (hRT : ∀ u, R (T u) = T (R u)) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hTu : scalarMeasure R hR (T u) ≤ ν) :
    dominatingOrbit R hR (T u) hTu = T.comp (dominatingOrbit R hR u hu) := by
  apply DFunLike.ext
  have he : (dominatingOrbit R hR (T u) hTu : Lp ℝ 2 ν → H) =
      fun f => T (dominatingOrbit R hR u hu f) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (T u) hTu).continuous
    · exact T.continuous.comp (dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      exact cfcHom_realLinear R hR T hRT f u
  exact congrFun he

/-- The actual bounded Borel calculus also preserves every bounded real-linear intertwiner. -/
lemma boundedBorelCalculus_realLinear (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℝ] H) (hRT : ∀ u, R (T u) = T (R u))
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f (T u) = T (boundedBorelCalculus R hR f u) := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (T u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hTu : scalarMeasure R hR (T u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun S : Lp ℝ 2 ν →L[ℝ] H => S ((f.memLp ν).toLp f))
    (dominatingOrbit_realLinear R hR T hRT u hu hTu)
  simpa only [ContinuousLinearMap.comp_apply, dominatingOrbit_bounded,
    boundedBorelCalculus_apply] using he

end Erdos287.MaassPoincare.Conjugation
