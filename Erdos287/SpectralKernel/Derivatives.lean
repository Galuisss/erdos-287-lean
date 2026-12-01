import Erdos287.SpectralKernel.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual argument derivatives of the positive real-order modified Bessel integral. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def firstIntegrand (r x v : ℝ) : ℝ := -Real.cosh v * integrand r x v
def secondIntegrand (r x v : ℝ) : ℝ := Real.cosh v ^ 2 * integrand r x v
def firstDerivative (r x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), firstIntegrand r x v
def secondDerivative (r x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), secondIntegrand r x v

lemma cosh_mul_le_cosh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a * Real.cosh b ≤ Real.cosh (a + b) := by
  rw [Real.cosh_add]
  have h := mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr hb)
  linarith

lemma firstIntegrand_majorant {r a x v : ℝ} (hr : 0 ≤ r) (hax : a ≤ x) (hv : 0 ≤ v) :
    |firstIntegrand r x v| ≤ integrand (r + 1) a v := by
  have hc := cosh_mul_le_cosh_add hv (mul_nonneg hr hv)
  have he : Real.exp (-x * Real.cosh v) ≤ Real.exp (-a * Real.cosh v) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v])
  rw [firstIntegrand, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos v),
    abs_of_nonneg (integrand_nonneg r x v)]
  have hm := mul_le_mul he hc (mul_nonneg (Real.cosh_pos v).le (Real.cosh_pos (r * v)).le)
    (Real.exp_pos _).le
  convert hm using 1 <;> simp only [integrand]
  · ring
  · congr 2
    ring

lemma secondIntegrand_majorant {r a x v : ℝ} (hr : 0 ≤ r) (hax : a ≤ x) (hv : 0 ≤ v) :
    |secondIntegrand r x v| ≤ integrand (r + 2) a v := by
  have hs : Real.cosh v ^ 2 ≤ Real.cosh (2 * v) := by
    rw [Real.cosh_two_mul]
    nlinarith [sq_nonneg (Real.sinh v)]
  have hc := (mul_le_mul_of_nonneg_right hs (Real.cosh_pos (r * v)).le).trans
    (cosh_mul_le_cosh_add (mul_nonneg (by norm_num) hv) (mul_nonneg hr hv))
  have he : Real.exp (-x * Real.cosh v) ≤ Real.exp (-a * Real.cosh v) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v])
  rw [secondIntegrand, abs_mul, abs_pow, abs_of_pos (Real.cosh_pos v),
    abs_of_nonneg (integrand_nonneg r x v)]
  have hm := mul_le_mul he hc (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
    (Real.exp_pos _).le
  convert hm using 1 <;> simp only [integrand]
  · ring
  · congr 2
    ring

lemma integrable_firstIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (firstIntegrand r x) (Ici 0) := by
  have hc : Continuous (firstIntegrand r x) := by unfold firstIntegrand integrand; fun_prop
  apply (integrable_integrand (r + 1) hx).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  simpa only [Real.norm_eq_abs] using firstIntegrand_majorant hr le_rfl hv

lemma integrable_secondIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (secondIntegrand r x) (Ici 0) := by
  have hc : Continuous (secondIntegrand r x) := by unfold secondIntegrand integrand; fun_prop
  apply (integrable_integrand (r + 2) hx).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  simpa only [Real.norm_eq_abs] using secondIntegrand_majorant hr le_rfl hv

lemma hasDerivAt_integrand_argument (r x v : ℝ) :
    HasDerivAt (fun x => integrand r x v) (firstIntegrand r x v) x := by
  have hd := (((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).mul_const (Real.cosh (r * v))
  change HasDerivAt (fun x => Real.exp (-x * Real.cosh v) * Real.cosh (r * v)) _ x
  convert! hd using 1
  · funext s
    simp only [Pi.neg_apply, id_eq, neg_mul]
  · simp only [firstIntegrand, integrand, one_mul, Pi.neg_apply, id_eq, neg_mul]
    ring

lemma hasDerivAt_firstIntegrand_argument (r x v : ℝ) :
    HasDerivAt (fun x => firstIntegrand r x v) (secondIntegrand r x v) x := by
  have h := (hasDerivAt_integrand_argument r x v).const_mul (-Real.cosh v)
  change HasDerivAt (fun x => -Real.cosh v * integrand r x v) _ x
  convert! h using 1
  dsimp [firstIntegrand, secondIntegrand]
  ring

theorem hasDerivAt_K {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    HasDerivAt (K r) (firstDerivative r x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => integrand r x v)
    (F' := fun x v => firstIntegrand r x v) (bound := integrand (r + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_integrand r s).aestronglyMeasurable))
    (integrable_integrand r hx)
    (by have hc : Continuous (firstIntegrand r x) := by unfold firstIntegrand integrand; fun_prop
        exact hc.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      simpa only [Real.norm_eq_abs] using firstIntegrand_majorant hr hs.1 hv)
    (integrable_integrand (r + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_integrand_argument r s v))
  exact h.2

theorem hasDerivAt_firstDerivative {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    HasDerivAt (firstDerivative r) (secondDerivative r x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc (s : ℝ) : Continuous (firstIntegrand r s) := by unfold firstIntegrand integrand; fun_prop
  have hc2 : Continuous (secondIntegrand r x) := by unfold secondIntegrand integrand; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => firstIntegrand r x v)
    (F' := fun x v => secondIntegrand r x v) (bound := integrand (r + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (hc s).aestronglyMeasurable))
    (integrable_firstIntegrand hr hx) hc2.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      simpa only [Real.norm_eq_abs] using secondIntegrand_majorant hr hs.1 hv)
    (integrable_integrand (r + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_firstIntegrand_argument r s v))
  exact h.2

end

end Erdos287.SpectralKernel
