import Erdos287.KuznetsovRadial.SameSignKAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The genuine complex-argument K integral is analytic on the right half-plane. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def complexKIntegrand (ν z : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-z * (Real.cosh v : ℂ)) * Complex.cosh (ν * (v : ℂ))

def complexKFirstIntegrand (ν z : ℂ) (v : ℝ) : ℂ :=
  -(Real.cosh v : ℂ) * complexKIntegrand ν z v

def complexKIntegral (ν z : ℂ) : ℂ :=
  ∫ v : ℝ in Ici 0, complexKIntegrand ν z v

lemma complexKIntegral_ofReal (ν : ℂ) (x : ℝ) : complexKIntegral ν x = K ν x := by
  unfold complexKIntegral K
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    simp only [complexKIntegrand, kIntegrand, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp])

lemma norm_complexKIntegrand (ν z : ℂ) (v : ℝ) :
    ‖complexKIntegrand ν z v‖ = ‖kIntegrand ν z.re v‖ := by
  rw [complexKIntegrand, kIntegrand, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma norm_complexKFirstIntegrand (ν z : ℂ) (v : ℝ) :
    ‖complexKFirstIntegrand ν z v‖ = ‖BesselConnection.firstIntegrand ν z.re v‖ := by
  simp only [complexKFirstIntegrand, BesselConnection.firstIntegrand, norm_mul, norm_complexKIntegrand]

lemma continuous_complexKIntegrand (ν z : ℂ) : Continuous (complexKIntegrand ν z) := by
  unfold complexKIntegrand
  fun_prop

lemma continuous_complexKFirstIntegrand (ν z : ℂ) : Continuous (complexKFirstIntegrand ν z) := by
  unfold complexKFirstIntegrand
  exact (by fun_prop : Continuous (fun v : ℝ => -(Real.cosh v : ℂ))).mul (continuous_complexKIntegrand ν z)

theorem integrable_complexKIntegrand (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (complexKIntegrand ν z) (Ici 0) := by
  apply (integrable_kIntegrand ν hz).norm.mono' (continuous_complexKIntegrand ν z).aestronglyMeasurable
  exact Eventually.of_forall (fun v => (norm_complexKIntegrand ν z v).le)

lemma hasDerivAt_complexKIntegrand (ν z : ℂ) (v : ℝ) :
    HasDerivAt (fun w : ℂ => complexKIntegrand ν w v) (complexKFirstIntegrand ν z v) z := by
  have hh := (((hasDerivAt_id z).neg.mul_const (Real.cosh v : ℂ)).cexp).mul_const (Complex.cosh (ν * (v : ℂ)))
  convert! hh using 1
  simp only [complexKFirstIntegrand, complexKIntegrand, Pi.neg_apply, id_eq, neg_mul, one_mul]
  ring

/-- Differentiation of the genuine complex K integral, with an actual K majorant. -/
theorem hasDerivAt_complexKIntegral (ν : ℂ) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (complexKIntegral ν) (∫ v : ℝ in Ici 0, complexKFirstIntegrand ν z₀ v) z₀ := by
  let a : ℝ := z₀.re / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : Metric.closedBall z₀ a ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ ha
  have hb : ∀ᵐ v : ℝ ∂volume.restrict (Ici 0), ∀ z ∈ Metric.closedBall z₀ a,
      ‖complexKFirstIntegrand ν z v‖ ≤ SpectralKernel.integrand (|ν.re| + 1) a v := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    intro z hz
    have hd : ‖z - z₀‖ ≤ a := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr := (Complex.abs_re_le_norm (z - z₀)).trans hd
    simp only [Complex.sub_re] at hr
    have hzr : a ≤ z.re := by dsimp [a] at *; linarith [(abs_le.mp hr).1]
    rw [norm_complexKFirstIntegrand]
    exact BesselConnection.norm_firstIntegrand_le ν hzr hv
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun z v => complexKIntegrand ν z v)
    (F' := fun z v => complexKFirstIntegrand ν z v)
    (bound := SpectralKernel.integrand (|ν.re| + 1) a) hn
    (Eventually.of_forall (fun z => (continuous_complexKIntegrand ν z).aestronglyMeasurable))
    (integrable_complexKIntegrand ν hz₀) (continuous_complexKFirstIntegrand ν z₀).aestronglyMeasurable
    hb (SpectralKernel.integrable_integrand (|ν.re| + 1) ha)
    (Eventually.of_forall (fun v z _ => hasDerivAt_complexKIntegrand ν z v))
  exact hh.2

def kRightHalfPlane : Set ℂ := {z | 0 < z.re}

lemma isOpen_kRightHalfPlane : IsOpen kRightHalfPlane := isOpen_lt continuous_const Complex.continuous_re

lemma convex_kRightHalfPlane : Convex ℝ kRightHalfPlane := convex_halfSpace_gt Complex.reLm.isLinear 0

theorem analyticOnNhd_complexKIntegral (ν : ℂ) :
    AnalyticOnNhd ℂ (complexKIntegral ν) kRightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_kRightHalfPlane
  intro z hz
  exact (hasDerivAt_complexKIntegral ν hz).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_nativeKContinuation_right (ν : ℂ) :
    AnalyticOnNhd ℂ (nativeKContinuation ν) kRightHalfPlane := by
  intro z hz
  apply analyticAt_nativeKContinuation_argument ν
  rw [Complex.mem_slitPlane_iff]
  left
  have he : (z / 2).re = z.re / 2 := by simp
  rw [he]
  exact div_pos hz (by norm_num)

end

end Erdos287.KuznetsovRadial
