import Erdos287.BesselConnection.Schlafli
import Erdos287.SpectralKernel.Derivatives

/-! Two genuine argument derivatives of K at every complex order. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def firstIntegrand (ν : ℂ) (x v : ℝ) : ℂ := -(Real.cosh v : ℂ) * kIntegrand ν x v
def secondIntegrand (ν : ℂ) (x v : ℝ) : ℂ := (Real.cosh v : ℂ) ^ 2 * kIntegrand ν x v
def firstDerivative (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), firstIntegrand ν x v
def secondDerivative (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), secondIntegrand ν x v

lemma cosh_abs_order (r v : ℝ) : Real.cosh (|r| * v) = Real.cosh (r * v) := by
  rw [← Real.cosh_abs (|r| * v), ← Real.cosh_abs (r * v), abs_mul, abs_mul, abs_abs]

lemma norm_kIntegrand_le_absOrder (ν : ℂ) (x v : ℝ) :
    ‖kIntegrand ν x v‖ ≤ SpectralKernel.integrand |ν.re| x v := by
  simpa only [SpectralKernel.integrand, cosh_abs_order] using norm_kIntegrand_le ν x v

lemma norm_firstIntegrand_le (ν : ℂ) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖firstIntegrand ν x v‖ ≤ SpectralKernel.integrand (|ν.re| + 1) a v := by
  have h := SpectralKernel.firstIntegrand_majorant (abs_nonneg ν.re) hax hv
  rw [firstIntegrand, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_kIntegrand_le_absOrder ν x v)
    (Real.cosh_pos v).le)
  simpa only [SpectralKernel.firstIntegrand, abs_mul, abs_neg,
    abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using h

lemma norm_secondIntegrand_le (ν : ℂ) {a x v : ℝ} (hax : a ≤ x) (hv : 0 ≤ v) :
    ‖secondIntegrand ν x v‖ ≤ SpectralKernel.integrand (|ν.re| + 2) a v := by
  have h := SpectralKernel.secondIntegrand_majorant (abs_nonneg ν.re) hax hv
  rw [secondIntegrand, norm_mul, norm_pow, Complex.norm_of_nonneg (Real.cosh_pos v).le]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_kIntegrand_le_absOrder ν x v)
    (sq_nonneg (Real.cosh v)))
  simpa only [SpectralKernel.secondIntegrand, abs_mul, abs_pow,
    abs_of_pos (Real.cosh_pos v), abs_of_nonneg (SpectralKernel.integrand_nonneg _ _ _)] using h

lemma continuous_firstIntegrand (ν : ℂ) (x : ℝ) : Continuous (firstIntegrand ν x) := by
  unfold firstIntegrand kIntegrand
  fun_prop

lemma continuous_secondIntegrand (ν : ℂ) (x : ℝ) : Continuous (secondIntegrand ν x) := by
  unfold secondIntegrand kIntegrand
  fun_prop

lemma integrable_firstIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (firstIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (|ν.re| + 1) hx).mono'
    (continuous_firstIntegrand ν x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_firstIntegrand_le ν le_rfl hv

lemma integrable_secondIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (secondIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand (|ν.re| + 2) hx).mono'
    (continuous_secondIntegrand ν x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  exact norm_secondIntegrand_le ν le_rfl hv

lemma hasDerivAt_kIntegrand_argument (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun x => kIntegrand ν x v) (firstIntegrand ν x v) x := by
  have hd := ((((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).ofReal_comp).mul_const
    (Complex.cosh (ν * (v : ℂ)))
  convert! hd using 1
  · funext s
    simp only [kIntegrand, Pi.neg_apply, id_eq, neg_mul]
  · simp only [firstIntegrand, kIntegrand, Pi.neg_apply, id_eq, neg_mul,
      one_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

lemma hasDerivAt_firstIntegrand_argument (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun x => firstIntegrand ν x v) (secondIntegrand ν x v) x := by
  have hd := (hasDerivAt_kIntegrand_argument ν x v).const_mul (-(Real.cosh v : ℂ))
  convert! hd using 1
  simp only [firstIntegrand, secondIntegrand]
  ring

/-- Differentiation in the physical argument under the absolutely convergent K integral. -/
theorem hasDerivAt_K (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K ν) (firstDerivative ν x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => kIntegrand ν x v)
    (F' := fun x v => firstIntegrand ν x v)
    (bound := SpectralKernel.integrand (|ν.re| + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_kIntegrand ν s).aestronglyMeasurable))
    (integrable_kIntegrand ν hx) (continuous_firstIntegrand ν x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_firstIntegrand_le ν hs.1 hv)
    (SpectralKernel.integrable_integrand (|ν.re| + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_kIntegrand_argument ν s v))
  exact h.2

theorem hasDerivAt_firstDerivative (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstDerivative ν) (secondDerivative ν x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => firstIntegrand ν x v)
    (F' := fun x v => secondIntegrand ν x v)
    (bound := SpectralKernel.integrand (|ν.re| + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_firstIntegrand ν s).aestronglyMeasurable))
    (integrable_firstIntegrand ν hx) (continuous_secondIntegrand ν x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      exact norm_secondIntegrand_le ν hs.1 hv)
    (SpectralKernel.integrable_integrand (|ν.re| + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_firstIntegrand_argument ν s v))
  exact h.2

end
end Erdos287.BesselConnection
