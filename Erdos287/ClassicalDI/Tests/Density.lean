import Erdos287.BesselOrder.TestFunction
import Mathlib.Analysis.Convolution

/-! Sixteen uniform factors convolved with a concrete smooth probability density. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals
open scoped ContDiff Convolution

def uniformWidth : ℝ := 1 / 50
def seed (x : ℝ) : ℝ := 50 * BesselOrder.logDensity (50 * x + 1 / 2)

theorem uniformWidth_pos : 0 < uniformWidth := by norm_num [uniformWidth]

theorem seed_contDiff : ContDiff ℝ ∞ seed :=
  contDiff_const.mul (BesselOrder.logDensity_contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem seed_nonneg (x : ℝ) : 0 ≤ seed x :=
  mul_nonneg (by norm_num) (BesselOrder.logDensity_nonneg _)

theorem seed_support : Function.support seed ⊆ Icc (-(1 / 100 : ℝ)) (1 / 100) := by
  intro x hx
  have h : BesselOrder.logDensity (50 * x + 1 / 2) ≠ 0 := by
    intro hz
    apply hx
    change 50 * BesselOrder.logDensity (50 * x + 1 / 2) = 0
    rw [hz, mul_zero]
  obtain ⟨hlo, hhi⟩ := BesselOrder.support_logDensity h
  constructor <;> linarith

theorem seed_hasCompactSupport : HasCompactSupport seed :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc seed_support

theorem seed_integrable : Integrable seed :=
  seed_contDiff.continuous.integrable_of_hasCompactSupport seed_hasCompactSupport

theorem integral_seed : (∫ x : ℝ, seed x) = 1 := by
  unfold seed
  rw [integral_const_mul]
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => BesselOrder.logDensity (x + 1 / 2)) (50 : ℝ)
  rw [h, integral_add_right_eq_self, BesselOrder.integral_logDensity]
  norm_num

def uniformDensity (a t : ℝ) : ℝ := (Ioc (0 : ℝ) a).indicator (fun _ => a⁻¹) t

theorem uniformDensity_integrable {a : ℝ} (ha : 0 < a) : Integrable (uniformDensity a) := by
  apply IntegrableOn.integrable_indicator
  · exact integrableOn_const (by simp)
  · exact measurableSet_Ioc

theorem integral_uniformDensity {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, uniformDensity a t) = 1 := by
  change (∫ t : ℝ, (Ioc (0 : ℝ) a).indicator (fun _ => a⁻¹) t) = 1
  rw [integral_indicator measurableSet_Ioc]
  simp [Real.volume_Ioc, ha.le, ha.ne', Measure.real]

theorem uniformAverage_eq_convolution {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    uniformAverage a f = uniformDensity a ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
  funext x
  rw [uniformAverage_fixed_interval, convolution_mul]
  have he : (fun t : ℝ => uniformDensity a t * f (x - t)) =
      (Ioc (0 : ℝ) a).indicator (fun t => a⁻¹ * f (x - t)) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) a <;> simp [uniformDensity, ht]
  rw [he, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le ha.le]
  ring

theorem uniformAverage_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) : Integrable (uniformAverage a f) := by
  rw [uniformAverage_eq_convolution ha]
  exact (uniformDensity_integrable ha).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf

theorem integral_uniformAverage {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) : (∫ x, uniformAverage a f x) = ∫ x, f x := by
  rw [uniformAverage_eq_convolution ha,
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (uniformDensity_integrable ha) hf,
    integral_uniformDensity ha, ContinuousLinearMap.mul_apply', one_mul]

theorem averageIterate_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (n : ℕ) : Integrable (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_integrable ha ih

theorem integral_averageIterate {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (n : ℕ) : (∫ x, averageIterate a f n x) = ∫ x, f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (integral_uniformAverage ha (averageIterate_integrable ha hf n)).trans ih

theorem uniformAverage_nonneg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ uniformAverage a f x := by
  exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf t)) ha.le

theorem averageIterate_nonneg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℝ) : 0 ≤ averageIterate a f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact uniformAverage_nonneg ha ih x

theorem uniformAverage_support {a l u : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Icc l u) :
    Function.support (uniformAverage a f) ⊆ Icc l (u + a) := by
  intro x hx
  have hzero (h : x < l ∨ u + a < x) : uniformAverage a f x = 0 := by
    unfold uniformAverage
    have he : (∫ t in x - a..x, f t) = ∫ _t in x - a..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : x - a ≤ x)] at ht
      by_contra hn
      have hs := hf hn
      rcases h with h | h <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [he]
    simp
  constructor
  · by_contra h
    exact hx (hzero (Or.inl (lt_of_not_ge h)))
  · by_contra h
    exact hx (hzero (Or.inr (lt_of_not_ge h)))

theorem averageIterate_support {a l u : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Function.support f ⊆ Icc l u) (n : ℕ) :
    Function.support (averageIterate a f n) ⊆ Icc l (u + n * a) := by
  induction n with
  | zero => simpa only [averageIterate, Nat.cast_zero, zero_mul, add_zero] using hf
  | succ n ih =>
    have h := uniformAverage_support ha ih
    intro x hx
    have hs := h hx
    refine ⟨hs.1, ?_⟩
    push_cast
    linarith [hs.2]

theorem uniformAverage_le_mass {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (x : ℝ) :
    uniformAverage a f x ≤ (∫ t, f t) / a := by
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ ha.le
  rw [intervalIntegral.integral_of_le (by linarith : x - a ≤ x)]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall hn)

theorem uniformAverage_le_bound {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ x, f x ≤ M) (x : ℝ) : uniformAverage a f x ≤ M := by
  apply (div_le_iff₀ ha).mpr
  calc
    (∫ t in x - a..x, f t) ≤ ∫ _t in x - a..x, M :=
      intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => hb t)
    _ = M * a := by simp; ring

theorem averageIterate_derivative_bound_mul {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ M)
    (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    |iteratedDeriv j (averageIterate a f n) x| ≤ M * (2 / a) ^ j := by
  have hb (n : ℕ) (x : ℝ) : averageIterate a f n x ≤ M := by
    induction n generalizing x with
    | zero => exact hhi x
    | succ n ih => exact uniformAverage_le_bound ha (averageIterate_contDiff hf a n).continuous ih x
  induction n generalizing j x with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [averageIterate, abs_of_nonneg (hlo x)] using hhi x
  | succ n ih =>
    cases j with
    | zero =>
      simpa [abs_of_nonneg (averageIterate_nonneg ha hlo (n + 1) x)] using hb (n + 1) x
    | succ j =>
      rw [averageIterate_iteratedDeriv_succ hf, abs_div, abs_of_pos ha]
      calc
        _ ≤ (|iteratedDeriv j (averageIterate a f n) x| +
            |iteratedDeriv j (averageIterate a f n) (x - a)|) / a :=
          div_le_div_of_nonneg_right (abs_sub _ _) ha.le
        _ ≤ (M * (2 / a) ^ j + M * (2 / a) ^ j) / a :=
          div_le_div_of_nonneg_right (add_le_add (ih j (by omega) x) (ih j (by omega) (x - a))) ha.le
        _ = M * (2 / a) ^ (j + 1) := by rw [pow_succ]; ring

def density (x : ℝ) : ℝ := averageIterate uniformWidth seed 16 (x + 4 / 25)

theorem density_contDiff : ContDiff ℝ ∞ density :=
  (averageIterate_contDiff seed_contDiff uniformWidth 16).comp (contDiff_id.add contDiff_const)

theorem density_nonneg (x : ℝ) : 0 ≤ density x :=
  averageIterate_nonneg uniformWidth_pos seed_nonneg _ _

theorem density_support : Function.support density ⊆ Icc (-(17 / 100 : ℝ)) (17 / 100) := by
  intro x hx
  obtain ⟨hl, hu⟩ := averageIterate_support uniformWidth_pos seed_support 16 hx
  norm_num [uniformWidth] at hl hu
  constructor <;> linarith

theorem density_hasCompactSupport : HasCompactSupport density :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc density_support

theorem density_integrable : Integrable density :=
  density_contDiff.continuous.integrable_of_hasCompactSupport density_hasCompactSupport

theorem integral_density : (∫ x : ℝ, density x) = 1 := by
  unfold density
  rw [integral_add_right_eq_self, integral_averageIterate uniformWidth_pos seed_integrable,
    integral_seed]

theorem averageIterate_succ_seed (a : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    averageIterate a f (n + 1) = averageIterate a (uniformAverage a f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change uniformAverage a (averageIterate a f (n + 1)) =
      uniformAverage a (averageIterate a (uniformAverage a f) n)
    rw [ih]

theorem density_deriv_bound (j : ℕ) (hj : j ≤ 12) (x : ℝ) :
    |iteratedDeriv j density x| ≤ 50 * (100 : ℝ) ^ j := by
  have he : density = fun x => averageIterate uniformWidth (uniformAverage uniformWidth seed) 15
      (x + 4 / 25) := by
    funext x
    exact congrFun (averageIterate_succ_seed uniformWidth seed 15) (x + 4 / 25)
  rw [he, iteratedDeriv_comp_add_const]
  have hbound (t : ℝ) : uniformAverage uniformWidth seed t ≤ 50 := by
    have h := uniformAverage_le_mass uniformWidth_pos seed_integrable seed_nonneg t
    rw [integral_seed] at h
    norm_num [uniformWidth] at h
    exact h
  have hh := averageIterate_derivative_bound_mul (M := 50) uniformWidth_pos
    (uniformAverage_contDiff seed_contDiff uniformWidth)
    (uniformAverage_nonneg uniformWidth_pos seed_nonneg)
    hbound 15 j (by omega) (x + 4 / 25)
  simpa only [uniformWidth, show (2 : ℝ) / (1 / 50) = 100 by norm_num] using hh

end
end Erdos287.ClassicalDI.Tests
