import Erdos287.BesselConnection.ArgumentDerivatives
import Erdos287.BesselConnection.OrderAnalytic

/-! Entire dependence of the physical K derivative on its complex order. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def firstOrderIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  -(Real.cosh v : ℂ) * orderIntegrand ν x v

lemma firstOrderIntegrand_ball_bound {ν₀ ν : ℂ} (hν : ν ∈ Metric.closedBall ν₀ 1)
    (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖firstOrderIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand (|ν₀.re| + 3) x v := by
  have hb := orderIntegrand_ball_bound hν x hv
  have hc := SpectralKernel.firstIntegrand_majorant
    (show 0 ≤ |ν₀.re| + 2 by positivity) (le_refl x) hv
  rw [firstOrderIntegrand, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  have hm := mul_le_mul_of_nonneg_left hb (Real.cosh_pos v).le
  have hc' : Real.cosh v * SpectralKernel.integrand (|ν₀.re| + 2) x v ≤
      SpectralKernel.integrand (|ν₀.re| + 3) x v := by
    simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
      abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _),
      show |ν₀.re| + 2 + 1 = |ν₀.re| + 3 by ring] using hc
  nlinarith only [hm, hc']

lemma hasDerivAt_firstIntegrand_order (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun z => firstIntegrand z x v) (firstOrderIntegrand ν x v) ν :=
  (hasDerivAt_kIntegrand_order ν x v).const_mul (-(Real.cosh v : ℂ))

/-- The first physical derivative is entire in the order, with its actual differentiated integral. -/
theorem hasDerivAt_firstDerivative_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => firstDerivative z x)
      (∫ v in Ici (0 : ℝ), firstOrderIntegrand ν x v) ν := by
  have hn : Metric.closedBall ν 1 ∈ 𝓝 ν := Metric.closedBall_mem_nhds _ (by norm_num)
  have hm : AEStronglyMeasurable (firstOrderIntegrand ν x) (volume.restrict (Ici 0)) := by
    apply Continuous.aestronglyMeasurable
    unfold firstOrderIntegrand orderIntegrand
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun z v => firstIntegrand z x v) (F' := fun z v => firstOrderIntegrand z x v)
    (bound := fun v => 2 * SpectralKernel.integrand (|ν.re| + 3) x v) hn
    (Eventually.of_forall (fun z => (continuous_firstIntegrand z x).aestronglyMeasurable))
    (integrable_firstIntegrand ν hx) hm ?_
    ((SpectralKernel.integrable_integrand (|ν.re| + 3) hx).const_mul 2)
    (Eventually.of_forall (fun v z _ => hasDerivAt_firstIntegrand_order z x v))
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact fun z hz => firstOrderIntegrand_ball_bound hz x hv

theorem differentiable_firstDerivative_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν => firstDerivative ν x) :=
  fun ν => (hasDerivAt_firstDerivative_order ν hx).differentiableAt

theorem analyticOnNhd_firstDerivative_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun ν => firstDerivative ν x) univ :=
  (differentiable_firstDerivative_order hx).differentiableOn.analyticOnNhd isOpen_univ

end
end Erdos287.BesselConnection
