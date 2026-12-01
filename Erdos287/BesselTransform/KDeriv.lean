import Erdos287.BesselTransform.KBasic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Two derivatives of the actual imaginary-order K integral in its positive argument. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kCosine0 (y x v : ℝ) : ℝ := Real.exp (-x * Real.cosh v) * Real.cos (y * v)
def kCosine1 (y x v : ℝ) : ℝ := -Real.cosh v * kCosine0 y x v
def kCosine2 (y x v : ℝ) : ℝ := Real.cosh v ^ 2 * kCosine0 y x v

def kCosine (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine0 y x v
def kCosineDeriv (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine1 y x v
def kCosineDeriv2 (y x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), kCosine2 y x v

lemma K_imag_eq_kCosine (y x : ℝ) : K ((y : ℂ) * Complex.I) x = (kCosine y x : ℂ) :=
  K_imag y x

lemma continuous_kCosine0 (y x : ℝ) : Continuous (kCosine0 y x) := by unfold kCosine0; fun_prop
lemma continuous_kCosine1 (y x : ℝ) : Continuous (kCosine1 y x) := by unfold kCosine1 kCosine0; fun_prop
lemma continuous_kCosine2 (y x : ℝ) : Continuous (kCosine2 y x) := by unfold kCosine2 kCosine0; fun_prop

lemma abs_kCosine0_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine0 y x v| ≤ Real.exp (-a * Real.cosh v) := by
  rw [kCosine0, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-x * Real.cosh v) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_one]; apply Real.exp_le_exp.mpr; nlinarith [Real.cosh_pos v]

lemma abs_kCosine1_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine1 y x v| ≤ SpectralKernel.integrand 1 a v := by
  rw [kCosine1, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos _)]
  have h := mul_le_mul_of_nonneg_left (abs_kCosine0_le hax y v) (Real.cosh_pos v).le
  simpa only [SpectralKernel.integrand, one_mul, mul_one, mul_comm] using h

lemma abs_kCosine2_le {a x : ℝ} (hax : a ≤ x) (y v : ℝ) :
    |kCosine2 y x v| ≤ SpectralKernel.integrand 2 a v := by
  rw [kCosine2, abs_mul, abs_pow, abs_of_pos (Real.cosh_pos _)]
  have hcosh : Real.cosh v ^ 2 ≤ Real.cosh (2 * v) := by
    rw [Real.cosh_two_mul]
    nlinarith [sq_nonneg (Real.sinh v)]
  calc
    _ ≤ Real.cosh v ^ 2 * Real.exp (-a * Real.cosh v) :=
      mul_le_mul_of_nonneg_left (abs_kCosine0_le hax y v) (sq_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcosh (Real.exp_pos (-a * Real.cosh v)).le
      simpa only [SpectralKernel.integrand, mul_comm] using h

lemma integrable_kCosine0 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine0 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 0 hx).mono' (continuous_kCosine0 y x).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  simpa only [Real.norm_eq_abs, SpectralKernel.integrand, zero_mul, Real.cosh_zero, mul_one] using
    abs_kCosine0_le (le_refl x) y v

lemma integrable_kCosine1 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine1 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 1 hx).mono' (continuous_kCosine1 y x).aestronglyMeasurable
  exact Eventually.of_forall (fun v ↦ by simpa only [Real.norm_eq_abs] using abs_kCosine1_le (le_refl x) y v)

lemma integrable_kCosine2 (y : ℝ) {x : ℝ} (hx : 0 < x) : IntegrableOn (kCosine2 y x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand 2 hx).mono' (continuous_kCosine2 y x).aestronglyMeasurable
  exact Eventually.of_forall (fun v ↦ by simpa only [Real.norm_eq_abs] using abs_kCosine2_le (le_refl x) y v)

lemma hasDerivAt_kCosine0 (y x v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ kCosine0 y x v) (kCosine1 y x v) x := by
  have hd := (((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).mul_const (Real.cos (y * v))
  change HasDerivAt (fun x : ℝ ↦ Real.exp (-x * Real.cosh v) * Real.cos (y * v)) _ x
  convert! hd using 1
  · funext s
    simp only [Pi.neg_apply, id_eq, neg_mul]
  · simp only [kCosine1, kCosine0, Pi.neg_apply, id_eq, one_mul, neg_mul]
    ring

lemma hasDerivAt_kCosine1 (y x v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ kCosine1 y x v) (kCosine2 y x v) x := by
  have hd := (hasDerivAt_kCosine0 y x v).const_mul (-Real.cosh v)
  change HasDerivAt (fun x : ℝ ↦ -Real.cosh v * kCosine0 y x v) _ x
  convert! hd using 1
  dsimp [kCosine2, kCosine1]
  ring

/-- Differentiation of the actual convergent cosine integral in its positive argument. -/
theorem hasDerivAt_kCosine (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kCosine y) (kCosineDeriv y x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v : ℝ ↦ kCosine0 y x v)
    (F' := fun x v : ℝ ↦ kCosine1 y x v)
    (bound := SpectralKernel.integrand 1 (x / 2)) hn
    (Eventually.of_forall (fun s ↦ (continuous_kCosine0 y s).aestronglyMeasurable))
    (integrable_kCosine0 y hx) (continuous_kCosine1 y x).aestronglyMeasurable
    (Eventually.of_forall (fun v s hs ↦ by
      simpa only [Real.norm_eq_abs] using abs_kCosine1_le hs.1 y v))
    (SpectralKernel.integrable_integrand 1 (by positivity))
    (Eventually.of_forall (fun v s _ ↦ hasDerivAt_kCosine0 y s v))
  exact h.2

/-- The second physical derivative is also the genuine differentiated integral. -/
theorem hasDerivAt_kCosineDeriv (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kCosineDeriv y) (kCosineDeriv2 y x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v : ℝ ↦ kCosine1 y x v)
    (F' := fun x v : ℝ ↦ kCosine2 y x v)
    (bound := SpectralKernel.integrand 2 (x / 2)) hn
    (Eventually.of_forall (fun s ↦ (continuous_kCosine1 y s).aestronglyMeasurable))
    (integrable_kCosine1 y hx) (continuous_kCosine2 y x).aestronglyMeasurable
    (Eventually.of_forall (fun v s hs ↦ by
      simpa only [Real.norm_eq_abs] using abs_kCosine2_le hs.1 y v))
    (SpectralKernel.integrable_integrand 2 (by positivity))
    (Eventually.of_forall (fun v s _ ↦ hasDerivAt_kCosine1 y s v))
  exact h.2

end
end Erdos287.BesselTransform
