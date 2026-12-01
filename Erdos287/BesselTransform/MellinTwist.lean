import Erdos287.BesselTransform.FourierParts

/-! Actual Mellin modulation of the source tests and its six-derivative logarithmic budget. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

lemma LogTest.integral_iteratedDeriv_norm_le_budget {Y : ℝ} (g : LogTest Y) {j : ℕ} (hj : j ≤ 6) :
    (∫ u : ℝ, ‖iteratedDeriv j g.profile u‖) ≤ derivativeBudget g := by
  exact Finset.single_le_sum (s := Finset.range 7) (a := j)
    (f := fun i : ℕ => ∫ u : ℝ, ‖iteratedDeriv i g.profile u‖)
    (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
    (by simp only [Finset.mem_range]; omega)

def logMellinPhase (t b u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * ((u + b : ℝ) : ℂ))

lemma contDiff_logMellinPhase (t b : ℝ) : ContDiff ℝ ∞ (logMellinPhase t b) := by
  unfold logMellinPhase
  have hadd : ContDiff ℝ ∞ (fun u : ℝ => u + b) := contDiff_id.add contDiff_const
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hadd)).cexp

lemma logMellinPhase_norm (t b u : ℝ) : ‖logMellinPhase t b u‖ = 1 := by
  rw [logMellinPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma hasDerivAt_logMellinPhase (t b u : ℝ) :
    HasDerivAt (logMellinPhase t b) ((-Complex.I * (t : ℂ)) * logMellinPhase t b u) u := by
  convert! (((hasDerivAt_id u).add_const b).ofReal_comp.const_mul (-Complex.I * (t : ℂ))).cexp using 1
  simp only [id_eq, Complex.ofReal_one, mul_one, logMellinPhase, add_comm]
  ring

lemma iteratedDeriv_logMellinPhase (t b : ℝ) (j : ℕ) :
    iteratedDeriv j (logMellinPhase t b) = fun u => (-Complex.I * (t : ℂ)) ^ j * logMellinPhase t b u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [((hasDerivAt_logMellinPhase t b u).const_mul ((-Complex.I * (t : ℂ)) ^ j)).deriv]
    ring

lemma norm_iteratedDeriv_logMellinPhase (t b : ℝ) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (logMellinPhase t b) u‖ = |t| ^ j := by
  rw [iteratedDeriv_logMellinPhase, norm_mul, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, logMellinPhase_norm, mul_one]

def LogTest.mellinTwist {Y : ℝ} (g : LogTest Y) (t : ℝ) : LogTest Y where
  profile u := logMellinPhase t (Real.log Y) u * g.profile u
  smooth := by
    have hc : ContDiff ℝ ∞ (logMellinPhase t (Real.log Y)) := contDiff_logMellinPhase t (Real.log Y)
    exact hc.mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro hg; exact hu (by simp only [hg, mul_zero]))

lemma LogTest.mellinTwist_physical {Y : ℝ} (g : LogTest Y) (t : ℝ) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    (g.mellinTwist t).physical x =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (Y * x) : ℂ)) * g.physical x := by
  simp only [LogTest.physical, ite_eq_left hx, LogTest.mellinTwist, logMellinPhase,
    Real.log_mul hY.ne' hx.ne']
  congr 2
  push_cast
  ring

lemma mellinTwist_derivative_integral_bound {Y : ℝ} (g : LogTest Y) (t : ℝ) {j : ℕ} (hj : j ≤ 6) :
    (∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist t).profile u‖) ≤
      64 * (1 + |t|) ^ 6 * derivativeBudget g := by
  let H := logMellinPhase t (Real.log Y)
  have hcH : ContDiff ℝ ∞ H := contDiff_logMellinPhase t (Real.log Y)
  have hform (u : ℝ) : iteratedDeriv j (g.mellinTwist t).profile u =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * iteratedDeriv i H u * iteratedDeriv (j - i) g.profile u :=
    iteratedDeriv_mul (hcH.of_le (by simp)).contDiffAt (g.smooth.of_le (by simp)).contDiffAt
  let B : ℝ → ℝ := fun u => ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) g.profile u‖
  have hBi (i : ℕ) : Integrable (fun u : ℝ =>
      (j.choose i : ℝ) * |t| ^ i * ‖iteratedDeriv (j - i) g.profile u‖) :=
    (g.iteratedDeriv_integrable (j - i)).norm.const_mul _
  have hB : Integrable B := integrable_finsetSum _ (fun i _ => hBi i)
  have hpoint (u : ℝ) : ‖iteratedDeriv j (g.mellinTwist t).profile u‖ ≤ B u := by
    rw [hform]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    simp only [norm_mul, Complex.norm_natCast, H, norm_iteratedDeriv_logMellinPhase]
    exact le_rfl
  calc
    _ ≤ ∫ u : ℝ, B u := integral_mono_ae ((g.mellinTwist t).iteratedDeriv_integrable j).norm hB
      (Filter.Eventually.of_forall hpoint)
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |t| ^ i * (∫ u : ℝ, ‖iteratedDeriv (j - i) g.profile u‖) := by
      rw [integral_finsetSum _ (fun i _ => hBi i)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((1 + |t|) ^ 6 * derivativeBudget g) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi6 : i ≤ 6 := by simp only [Finset.mem_range] at hi; omega
      have hp : |t| ^ i ≤ (1 + |t|) ^ 6 :=
        (pow_le_pow_left₀ (abs_nonneg t) (by linarith [abs_nonneg t]) i).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|) hi6)
      have hd := g.integral_iteratedDeriv_norm_le_budget (by omega : j - i ≤ 6)
      have hh := mul_le_mul hp hd (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (j.choose i) : (0 : ℝ) ≤ j.choose i)
    _ = (2 : ℝ) ^ j * ((1 + |t|) ^ 6 * derivativeBudget g) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := by
      have hp : (2 : ℝ) ^ j ≤ 64 := by
        convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj using 1 <;> norm_num
      have hweight : 0 ≤ (1 + |t|) ^ 6 * derivativeBudget g :=
        mul_nonneg (by positivity) (derivativeBudget_nonneg g)
      have hh := mul_le_mul_of_nonneg_right hp hweight
      simpa only [mul_assoc] using hh

theorem derivativeBudget_mellinTwist {Y : ℝ} (g : LogTest Y) (t : ℝ) :
    derivativeBudget (g.mellinTwist t) ≤ 448 * (1 + |t|) ^ 6 * derivativeBudget g := by
  change (∑ j ∈ Finset.range 7, ∫ u : ℝ, ‖iteratedDeriv j (g.mellinTwist t).profile u‖) ≤
    448 * (1 + |t|) ^ 6 * derivativeBudget g
  calc
    _ ≤ ∑ j ∈ Finset.range 7, 64 * (1 + |t|) ^ 6 * derivativeBudget g :=
      Finset.sum_le_sum (fun j hj => mellinTwist_derivative_integral_bound g t (by simp only [Finset.mem_range] at hj; omega))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end
end Erdos287.BesselTransform
