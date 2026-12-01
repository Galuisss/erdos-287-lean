import Erdos287.KernelIntegrals.OneDimensional
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set
open scoped ContDiff

def uniformAverage (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in x - a..x, f t) / a

def averageIterate (a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => uniformAverage a (averageIterate a f n)

theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in 0..x, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt

theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in 0..x, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · exact fun x ↦ (hasDerivAt_primitive hf.continuous x).differentiableAt
  · have heq : deriv (fun x ↦ ∫ t in 0..x, f t) = f :=
      funext fun x ↦ (hasDerivAt_primitive hf.continuous x).deriv
    rw [heq]
    exact hf

theorem uniformAverage_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    uniformAverage a f =
      fun x ↦ ((∫ t in 0..x, f t) - ∫ t in 0..x - a, f t) / a := by
  funext x
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rfl

theorem uniformAverage_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (uniformAverage a f) := by
  rw [uniformAverage_primitive hf.continuous]
  exact ((contDiff_primitive hf).sub ((contDiff_primitive hf).comp
    (contDiff_id.sub contDiff_const))).div_const a

theorem uniformAverage_deriv {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    deriv (uniformAverage a f) x = (f x - f (x - a)) / a := by
  rw [uniformAverage_primitive hf]
  convert ((hasDerivAt_primitive hf x).sub
    ((hasDerivAt_primitive hf (x - a)).comp x ((hasDerivAt_id x).sub_const a))).div_const a |>.deriv using 1 <;> simp

theorem averageIterate_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_contDiff ih a

theorem averageIterate_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (n : ℕ) :
    deriv (averageIterate a f (n + 1)) =
      fun x ↦ (averageIterate a f n x - averageIterate a f n (x - a)) / a := by
  funext x
  exact uniformAverage_deriv (averageIterate_contDiff hf a n).continuous a x

theorem averageIterate_iteratedDeriv_succ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (n j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x =
      (iteratedDeriv j (averageIterate a f n) x -
        iteratedDeriv j (averageIterate a f n) (x - a)) / a := by
  rw [iteratedDeriv_succ', averageIterate_deriv hf a n, iteratedDeriv_div_const]
  have hf' : ContDiffAt ℝ j (averageIterate a f n) x :=
    ((averageIterate_contDiff hf a n).of_le (by simp)).contDiffAt
  have hg' : ContDiffAt ℝ j (fun z ↦ averageIterate a f n (z - a)) x :=
    (((averageIterate_contDiff hf a n).comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub hf' hg']
  rw [iteratedDeriv_comp_sub_const]

theorem uniformAverage_bounds {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (x : ℝ) :
    0 ≤ uniformAverage a f x ∧ uniformAverage a f x ≤ 1 := by
  constructor
  · apply div_nonneg _ ha.le
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ ↦ hlo t)
  · apply (div_le_one ha).mpr
    calc
      (∫ t in x - a..x, f t) ≤ ∫ t in x - a..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _) intervalIntegrable_const
          (fun t _ ↦ hhi t)
      _ = a := by simp

theorem averageIterate_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ averageIterate a f n x ∧ averageIterate a f n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact ⟨hlo x, hhi x⟩
  | succ n ih =>
    exact uniformAverage_bounds (averageIterate_contDiff hf a n).continuous ha
      (fun x ↦ (ih x).1) (fun x ↦ (ih x).2) x

theorem averageIterate_derivative_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    |iteratedDeriv j (averageIterate a f n) x| ≤ (2 / a) ^ j := by
  induction n generalizing j x with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [averageIterate, abs_of_nonneg (hlo x)] using hhi x
  | succ n ih =>
    cases j with
    | zero =>
      have hb := averageIterate_bounds hf ha hlo hhi (n + 1) x
      simpa [abs_of_nonneg hb.1] using hb.2
    | succ j =>
      rw [averageIterate_iteratedDeriv_succ hf, abs_div, abs_of_pos ha]
      calc
        _ ≤ (|iteratedDeriv j (averageIterate a f n) x| +
            |iteratedDeriv j (averageIterate a f n) (x - a)|) / a :=
          div_le_div_of_nonneg_right (abs_sub _ _) ha.le
        _ ≤ ((2 / a) ^ j + (2 / a) ^ j) / a :=
          div_le_div_of_nonneg_right (add_le_add (ih j (by omega) x) (ih j (by omega) (x - a))) ha.le
        _ = (2 / a) ^ (j + 1) := by rw [pow_succ]; ring

theorem uniformAverage_fixed_interval {f : ℝ → ℝ} (a x : ℝ) :
    uniformAverage a f x = (∫ t in 0..a, f (x - t)) / a := by
  rw [intervalIntegral.integral_comp_sub_left]
  simp [uniformAverage]

theorem uniformAverage_antitone {f : ℝ → ℝ} (hf : Continuous f) (hmono : Antitone f)
    {a : ℝ} (ha : 0 < a) : Antitone (uniformAverage a f) := by
  intro x y hxy
  rw [uniformAverage_fixed_interval, uniformAverage_fixed_interval]
  apply div_le_div_of_nonneg_right _ ha.le
  apply intervalIntegral.integral_mono_on ha.le
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  intro t _
  exact hmono (sub_le_sub_right hxy t)

theorem averageIterate_antitone {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hmono : Antitone f)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : Antitone (averageIterate a f n) := by
  induction n with
  | zero => exact hmono
  | succ n ih => exact uniformAverage_antitone (averageIterate_contDiff hf a n).continuous ih ha

theorem averageIterate_eq_one_left {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hleft : ∀ x ≤ b, f x = 1) (n : ℕ) {x : ℝ} (hx : x ≤ b) :
    averageIterate a f n x = 1 := by
  induction n generalizing x with
  | zero => exact hleft x hx
  | succ n ih =>
    unfold averageIterate uniformAverage
    have heq : (∫ t in x - a..x, averageIterate a f n t) = ∫ _t in x - a..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      exact ih (ht.2.trans hx)
    rw [heq]
    simp [ne_of_gt ha]

theorem averageIterate_eq_zero_right {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hright : ∀ x, b ≤ x → f x = 0) (n : ℕ) {x : ℝ} (hx : b + n * a ≤ x) :
    averageIterate a f n x = 0 := by
  induction n generalizing x with
  | zero => exact hright x (by simpa using hx)
  | succ n ih =>
    unfold averageIterate uniformAverage
    have heq : (∫ t in x - a..x, averageIterate a f n t) = ∫ _t in x - a..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      apply ih
      push_cast at hx
      linarith [ht.1]
    rw [heq]
    simp

def transitionSeed (x : ℝ) : ℝ := 1 - Real.smoothTransition (4 * x - 1)

theorem transitionSeed_contDiff : ContDiff ℝ ∞ transitionSeed :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem transitionSeed_nonneg (x : ℝ) : 0 ≤ transitionSeed x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem transitionSeed_le_one (x : ℝ) : transitionSeed x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem transitionSeed_antitone : Antitone transitionSeed := by
  intro x y hxy
  apply sub_le_sub_left
  exact Real.smoothTransition.monotone (by linarith)

def cutoffWidth (r : ℕ) : ℝ := 1 / (2 * (r + 1 : ℕ))

def averagedCutoff (r : ℕ) : ℝ → ℝ :=
  averageIterate (cutoffWidth r) transitionSeed (r + 1)

theorem cutoffWidth_pos (r : ℕ) : 0 < cutoffWidth r := by unfold cutoffWidth; positivity

theorem averagedCutoff_bounds (r : ℕ) (x : ℝ) :
    0 ≤ averagedCutoff r x ∧ averagedCutoff r x ≤ 1 :=
  averageIterate_bounds transitionSeed_contDiff (cutoffWidth_pos r)
    transitionSeed_nonneg transitionSeed_le_one (r + 1) x

theorem averagedCutoff_contDiff (r : ℕ) : ContDiff ℝ ∞ (averagedCutoff r) :=
  averageIterate_contDiff transitionSeed_contDiff _ _

theorem averagedCutoff_antitone (r : ℕ) : Antitone (averagedCutoff r) :=
  averageIterate_antitone transitionSeed_contDiff transitionSeed_antitone (cutoffWidth_pos r) _

theorem averagedCutoff_eq_one {r : ℕ} {x : ℝ} (hx : x ≤ 0) : averagedCutoff r x = 1 := by
  apply averageIterate_eq_one_left (cutoffWidth_pos r) (b := 1 / 4)
  · intro t ht
    simp [transitionSeed, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0)]
  · linarith

theorem averagedCutoff_eq_zero {r : ℕ} {x : ℝ} (hx : 1 ≤ x) : averagedCutoff r x = 0 := by
  apply averageIterate_eq_zero_right (cutoffWidth_pos r) (b := 1 / 2)
  · intro t ht
    simp [transitionSeed, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]
  · have heq : (r + 1 : ℝ) * cutoffWidth r = 1 / 2 := by
      unfold cutoffWidth
      push_cast
      field_simp
    simpa only [Nat.cast_add, Nat.cast_one, heq, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] using hx

theorem averagedCutoff_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (x : ℝ) :
    |iteratedDeriv j (averagedCutoff r) x| ≤ (4 * (r : ℝ) + 4) ^ j := by
  have h := averageIterate_derivative_bound transitionSeed_contDiff (cutoffWidth_pos r)
    transitionSeed_nonneg transitionSeed_le_one (r + 1) j hj x
  have heq : 2 / cutoffWidth r = 4 * (r : ℝ) + 4 := by
    unfold cutoffWidth
    push_cast
    field_simp
    ring
  simpa only [averagedCutoff, heq] using h

end

end Erdos287.KernelIntegrals
