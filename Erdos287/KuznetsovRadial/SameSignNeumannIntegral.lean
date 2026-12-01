import Erdos287.KuznetsovRadial.SameSignNeumannKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual source integral of the Neumann projection, with all summation exchanges. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000

def neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  2 * weightedJProduct (2 * k + 1) z (Real.exp u) * g.profile u

def neumannKernelSourceMajorant {Y : ℝ} (g : LogTest Y) (z : ℂ) (n : ℕ) : ℝ :=
  (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
    (‖z‖ * (1 / 100 : ℝ) / 2) ^ n / (n.factorial : ℝ)

lemma neumannKernelSourceMajorant_nonneg {Y : ℝ} (g : LogTest Y) (z : ℂ) (n : ℕ) :
    0 ≤ neumannKernelSourceMajorant g z n := by
  unfold neumannKernelSourceMajorant
  positivity

lemma summable_neumannKernelSourceMajorant {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => neumannKernelSourceMajorant g z (2 * k + 1)) := by
  have hs : Summable (neumannKernelSourceMajorant g z) := by
    change Summable (fun n : ℕ =>
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
        (‖z‖ * (1 / 100 : ℝ) / 2) ^ n / (n.factorial : ℝ))
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z‖ * (1 / 100 : ℝ) / 2)).mul_left
      (2 * Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3))
  exact hs.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)

lemma norm_neumannKernelSourceTerm_le {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) (u : ℝ) :
    ‖neumannKernelSourceTerm g z k u‖ ≤
      neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
  by_cases hu : g.profile u = 0
  · simp only [neumannKernelSourceTerm, hu, mul_zero, norm_zero, le_refl]
  have hu' : Real.exp u ≤ 1 / 100 := (g.window u hu).2.2
  have hy : ‖((Real.exp u : ℝ) : ℂ)‖ ≤ 1 / 100 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)] using hu'
  have hh := norm_weightedJProduct_le (2 * k + 1) z (Real.exp u)
  rw [neumannKernelSourceTerm, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hh (by norm_num)).trans
  unfold neumannKernelSourceMajorant
  calc
    _ ≤ 2 * ((Real.exp (‖z‖ ^ 2 / 3) * Real.exp ((1 / 100 : ℝ) ^ 2 / 3)) *
        (‖z‖ * (1 / 100 : ℝ) / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
      gcongr
    _ = _ := by ring

lemma neumannKernelSourceTerm_eq_const {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    neumannKernelSourceTerm g z k = fun u : ℝ =>
      (2 * ((2 * k + 1 : ℕ) : ℂ) * nativeJNat (2 * k + 1) z) *
        (Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) (Real.exp u) * g.profile u) := by
  funext u
  unfold neumannKernelSourceTerm weightedJProduct nativeJNat
  ring

lemma integrable_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    Integrable (neumannKernelSourceTerm g z k) := by
  rw [neumannKernelSourceTerm_eq_const]
  exact (besselIntegral_integrable g _).const_mul _

lemma integral_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) (k : ℕ) :
    (∫ u : ℝ, neumannKernelSourceTerm g z k u) = neumannTerm g (2 * k + 1) z := by
  rw [neumannKernelSourceTerm_eq_const, integral_const_mul, ← holomorphicTransform_eq_logIntegral]
  unfold neumannTerm nativeJNat
  ring

lemma summable_integral_norm_neumannKernelSourceTerm {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Summable (fun k : ℕ => ∫ u : ℝ, ‖neumannKernelSourceTerm g z k u‖) := by
  have hD := derivativeBudget_nonneg g
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _
    ((summable_neumannKernelSourceMajorant g z).mul_right (derivativeBudget g))
  intro k
  have hM := neumannKernelSourceMajorant_nonneg g z (2 * k + 1)
  calc
    _ ≤ ∫ u : ℝ, neumannKernelSourceMajorant g z (2 * k + 1) * ‖g.profile u‖ := by
      exact integral_mono_ae (integrable_neumannKernelSourceTerm g z k).norm
        (g.integrable.norm.const_mul _) (Eventually.of_forall (norm_neumannKernelSourceTerm_le g z k))
    _ = neumannKernelSourceMajorant g z (2 * k + 1) * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hM

/-- The entire discrete projection is the true compact-source Neumann-kernel integral. -/
theorem neumannProjection_eq_kernelIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    neumannProjection g z = ∫ u : ℝ, neumannKernel z (Real.exp u) * g.profile u := by
  unfold neumannProjection
  simp_rw [← integral_neumannKernelSourceTerm g z]
  rw [integral_tsum_of_summable_integral_norm
    (integrable_neumannKernelSourceTerm g z) (summable_integral_norm_neumannKernelSourceTerm g z)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp only [neumannKernelSourceTerm, neumannKernel, tsum_mul_right]

/-- A concrete J₀/J₁ source integral for the actual discrete projection. -/
theorem neumannProjection_eq_lommelIntegral {Y : ℝ} (g : LogTest Y) {x : ℝ} (hx : 0 < x) :
    neumannProjection g x = ∫ u : ℝ,
      (((x : ℂ) * (Real.exp u : ℂ) *
          ((x : ℂ) * nativeJNat 1 x * nativeJNat 0 (Real.exp u) -
            (Real.exp u : ℂ) * nativeJNat 0 x * nativeJNat 1 (Real.exp u))) /
        ((x : ℂ) ^ 2 - (Real.exp u : ℂ) ^ 2)) * g.profile u := by
  rw [neumannProjection_eq_kernelIntegral]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (Real.log x)] with u hu
  have hxy : (x : ℂ) ^ 2 ≠ (Real.exp u : ℂ) ^ 2 := by
    intro h
    have hR : x ^ 2 = (Real.exp u) ^ 2 := by exact_mod_cast h
    have he : Real.exp u = x := by nlinarith [Real.exp_pos u]
    have hh := congrArg Real.log he
    exact hu (by simpa only [Real.log_exp] using hh)
  rw [neumannKernel_eq_lommel (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne') hxy]

end

end Erdos287.KuznetsovRadial
