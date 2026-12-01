import Erdos287.BesselTransform.Kernel
import Erdos287.BesselTransform.FourierParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The native Bessel series in logarithmic exponential coordinates. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology BigOperators

/-- The constant coefficient of the logarithmic Bessel exponential series. -/
def laplaceCoefficient (z : ℂ) (m : ℕ) : ℂ :=
  (-1 / 4 : ℂ) ^ m / ((m.factorial : ℂ) * orderProduct z m)

/-- Each actual logarithmic Bessel term is a single Fourier–Laplace exponential. -/
def exponentialTerm (z : ℂ) (m : ℕ) (u : ℝ) : ℂ :=
  laplaceCoefficient z m * Complex.exp (((2 * m : ℕ) : ℂ) * (u : ℂ) + z * (u : ℂ))

lemma term_exp_argument (z : ℂ) (m : ℕ) (u : ℝ) :
    term (-((Real.exp u : ℂ) / 2) ^ 2) z m =
      laplaceCoefficient z m * Complex.exp (((2 * m : ℕ) : ℂ) * (u : ℂ)) := by
  have hw : -((Real.exp u : ℂ) / 2) ^ 2 = (-1 / 4 : ℂ) * (Real.exp u : ℂ) ^ 2 := by ring
  rw [term, hw, mul_pow, ← pow_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  unfold laplaceCoefficient
  ring

lemma cpow_exp_div_two (z : ℂ) (u : ℝ) :
    ((Real.exp u : ℂ) / 2) ^ z =
      Complex.exp (-z * (Real.log 2 : ℂ)) * Complex.exp (z * (u : ℂ)) := by
  have hp : 0 < Real.exp u / 2 := by positivity
  rw [show (Real.exp u : ℂ) / 2 = ((Real.exp u / 2 : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
    Real.log_div (Real.exp_ne_zero u) (by norm_num), Real.log_exp]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma exponentialTerm_eq_phase_mul_term (z : ℂ) (m : ℕ) (u : ℝ) :
    exponentialTerm z m u = Complex.exp (z * (u : ℂ)) *
      term (-((Real.exp u : ℂ) / 2) ^ 2) z m := by
  rw [exponentialTerm, term_exp_argument, Complex.exp_add]
  ring

/-- The exact native J series, with its Gamma and logarithmic phase factored out. -/
theorem besselJ_log_series {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (u : ℝ) :
    Complex.besselJ z (Real.exp u) =
      Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
        ∑' m : ℕ, exponentialTerm z m u := by
  rw [Complex.besselJ, regularized_eq_tsum hz, cpow_exp_div_two]
  simp_rw [exponentialTerm_eq_phase_mul_term]
  rw [tsum_mul_left]
  ring

lemma LogTest.tsupport_iteratedDeriv_subset {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    tsupport (iteratedDeriv j g.profile) ⊆ tsupport g.profile := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

lemma LogTest.small_on_tsupport {Y : ℝ} (g : LogTest Y) {u : ℝ}
    (hu : u ∈ tsupport g.profile) : Real.exp u ≤ 1 / 100 := by
  have hs : IsClosed {u : ℝ | Real.exp u ≤ 1 / 100} := isClosed_le Real.continuous_exp continuous_const
  exact closure_minimal (fun u hu ↦ (g.window u hu).2.2) hs hu

lemma norm_exponentialTerm_le_geometric {z : ℂ} (hz : z.re = 0)
    {u : ℝ} (hu : Real.exp u ≤ 1 / 100) (m : ℕ) :
    ‖exponentialTerm z m u‖ ≤ (1 / 2 : ℝ) ^ m := by
  rw [exponentialTerm_eq_phase_mul_term, norm_mul, Complex.norm_exp]
  have he : (z * (u : ℂ)).re = 0 := by simp [Complex.mul_re, hz]
  rw [he, Real.exp_zero, one_mul]
  have h := norm_term_le_geometric (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num)
    (-((Real.exp u : ℂ) / 2) ^ 2) m
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_neg, norm_square_argument (Real.exp_pos _).le]
  have hs := small_argument_sq (Real.exp_pos u).le hu
  nlinarith

lemma exponentialTerm_mul_integrable {Y : ℝ} (g : LogTest Y) (z : ℂ) (m j : ℕ) :
    Integrable (fun u : ℝ ↦ exponentialTerm z m u * iteratedDeriv j g.profile u) := by
  have hc : Continuous (exponentialTerm z m) := by unfold exponentialTerm; fun_prop
  exact (hc.mul (ContDiff.continuous_iteratedDeriv j g.smooth (by simp))).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j).mul_left

lemma norm_exponentialTerm_mul_le {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z.re = 0)
    (m j : ℕ) (u : ℝ) :
    ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖ ≤
      (1 / 2 : ℝ) ^ m * ‖iteratedDeriv j g.profile u‖ := by
  by_cases hu : iteratedDeriv j g.profile u = 0
  · simp [hu]
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact norm_exponentialTerm_le_geometric hz
      (g.small_on_tsupport (g.tsupport_iteratedDeriv_subset j (subset_tsupport _ hu))) m

lemma summable_integral_norm_exponentialTerm_mul {Y : ℝ} (g : LogTest Y)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖exponentialTerm z m u * iteratedDeriv j g.profile u‖) := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m *
      (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)) := summable_geometric_two.mul_right _
  apply Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) _ hgeom
  intro m
  calc
    _ ≤ ∫ u : ℝ, (1 / 2 : ℝ) ^ m * ‖iteratedDeriv j g.profile u‖ :=
      integral_mono (exponentialTerm_mul_integrable g z m j).norm
        ((g.iteratedDeriv_integrable j).norm.const_mul _)
        (norm_exponentialTerm_mul_le g hz m j)
    _ = _ := integral_const_mul _ _

/-- Interchange is justified by a summable integral of the actual term norms. -/
theorem integral_tsum_exponentialTerm_mul {Y : ℝ} (g : LogTest Y)
    {z : ℂ} (hz : z.re = 0) (j : ℕ) :
    (∫ u : ℝ, ∑' m : ℕ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u := by
  exact (integral_tsum_of_summable_integral_norm
    (fun m ↦ exponentialTerm_mul_integrable g z m j)
    (summable_integral_norm_exponentialTerm_mul g hz j)).symm

lemma integral_exponentialTerm_eq_laplaceMoment {Y : ℝ} (g : LogTest Y)
    (z : ℂ) (m j : ℕ) :
    (∫ u : ℝ, exponentialTerm z m u * iteratedDeriv j g.profile u) =
      laplaceCoefficient z m * laplaceMoment g j (((2 * m : ℕ) : ℂ) + z) := by
  unfold exponentialTerm laplaceMoment
  simp_rw [add_mul, mul_assoc]
  rw [integral_const_mul]

end
end Erdos287.BesselTransform
