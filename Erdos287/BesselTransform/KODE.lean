import Erdos287.BesselTransform.KDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The actual modified Bessel equation, proved from the convergent cosine integral. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def kBoundary (y x v : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh v) *
    (-y * Real.sin (y * v) + x * Real.sinh v * Real.cos (y * v))

def kODEIntegrand (y x v : ℝ) : ℝ :=
  -(y ^ 2) * kCosine0 y x v -
    (x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v)

lemma hasDerivAt_kBoundary (y x v : ℝ) :
    HasDerivAt (kBoundary y x) (kODEIntegrand y x v) v := by
  have hE := ((Real.hasDerivAt_cosh v).const_mul (-x)).exp
  have hSin := ((hasDerivAt_id v).const_mul y).sin
  have hCos := ((hasDerivAt_id v).const_mul y).cos
  have hB := (hSin.const_mul (-y)).add (((Real.hasDerivAt_sinh v).mul hCos).const_mul x)
  convert! hE.mul hB using 1
  · funext s
    simp only [kBoundary, id_eq, Pi.mul_apply, Pi.add_apply]
    ring
  · simp only [kODEIntegrand, kCosine0, kCosine1, kCosine2, id_eq, mul_one, Pi.mul_apply, Pi.add_apply]
    rw [Real.cosh_sq]
    ring

lemma abs_sinh_le_cosh (v : ℝ) : |Real.sinh v| ≤ Real.cosh v := by
  have h₁ : 0 ≤ Real.cosh v + Real.sinh v := by rw [Real.cosh_add_sinh]; positivity
  have h₂ : 0 ≤ Real.cosh v - Real.sinh v := by rw [Real.cosh_sub_sinh]; positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_kBoundary_le {x : ℝ} (hx : 0 < x) (y v : ℝ) :
    |kBoundary y x v| ≤ (|y| + x * Real.cosh v) * Real.exp (-x * Real.cosh v) := by
  have hs : |-y * Real.sin (y * v)| ≤ |y| := by
    rw [abs_mul, abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (y * v)) (abs_nonneg y)
  have hc : |x * Real.sinh v * Real.cos (y * v)| ≤ x * Real.cosh v := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    calc
      _ ≤ (x * Real.cosh v) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_sinh_le_cosh v) hx.le)
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [kBoundary, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := (abs_add_le _ _).trans (add_le_add hs hc)
  have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-x * Real.cosh v)).le
  nlinarith

lemma tendsto_cosh_atTop_local : Tendsto Real.cosh atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 * b)))] with v hv
  have hhalf : Real.exp v / 2 ≤ Real.cosh v := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-v)]
  linarith

lemma tendsto_kBoundary_atTop {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Tendsto (kBoundary y x) atTop (𝓝 0) := by
  have hu : Tendsto (fun v : ℝ ↦ x * Real.cosh v) atTop atTop :=
    Tendsto.const_mul_atTop hx tendsto_cosh_atTop_local
  have h₀ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul |y|
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have hsum : Tendsto (fun v : ℝ ↦ (|y| + x * Real.cosh v) * Real.exp (-x * Real.cosh v))
      atTop (𝓝 0) := by
    convert h₀.add h₁ using 1
    · funext v
      simp only [Function.comp_apply, pow_one]
      ring
    · norm_num
  apply squeeze_zero_norm _ hsum
  intro v
  simpa only [Real.norm_eq_abs] using abs_kBoundary_le hx y v

lemma integrable_kODEIntegrand (y : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kODEIntegrand y x) (Ici 0) := by
  have h₀ := integrable_kCosine0 y hx
  have h₁ := integrable_kCosine1 y hx
  have h₂ := integrable_kCosine2 y hx
  exact (h₀.const_mul (-(y ^ 2))).sub (((h₂.const_mul (x ^ 2)).add (h₁.const_mul x)).sub
    (h₀.const_mul (x ^ 2)))

/-- The standard modified Bessel equation follows by integration by parts in its true integral. -/
theorem kCosine_bessel_equation (y : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * kCosineDeriv2 y x + x * kCosineDeriv y x + (y ^ 2 - x ^ 2) * kCosine y x = 0 := by
  have hi₀ := integrable_kCosine0 y hx
  have hi₁ := integrable_kCosine1 y hx
  have hi₂ := integrable_kCosine2 y hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (fun v _ ↦ hasDerivAt_kBoundary y x v)
    ((integrable_kODEIntegrand y hx).mono_set Ioi_subset_Ici_self) (tendsto_kBoundary_atTop hx y)
  simp only [kBoundary, Real.cosh_zero, mul_zero, Real.sin_zero, Real.sinh_zero, Real.cos_zero,
    zero_mul, mul_one, add_zero, sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  change (∫ v in Ici (0 : ℝ), -(y ^ 2) * kCosine0 y x v -
    (x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v)) = 0 at h
  have hAdd : Integrable (fun v ↦ x ^ 2 * kCosine2 y x v + x * kCosine1 y x v) (volume.restrict (Ici 0)) := by
    convert! (hi₂.const_mul (x ^ 2)).add (hi₁.const_mul x) using 1
  have hSub : Integrable (fun v ↦ x ^ 2 * kCosine2 y x v + x * kCosine1 y x v - x ^ 2 * kCosine0 y x v) (volume.restrict (Ici 0)) := by
    convert! hAdd.sub (hi₀.const_mul (x ^ 2)) using 1
  rw [integral_sub (hi₀.const_mul (-(y ^ 2))) hSub,
    integral_sub hAdd (hi₀.const_mul (x ^ 2)),
    integral_add (hi₂.const_mul (x ^ 2)) (hi₁.const_mul x),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change -(y ^ 2) * kCosine y x -
    (x ^ 2 * kCosineDeriv2 y x + x * kCosineDeriv y x - x ^ 2 * kCosine y x) = 0 at h
  nlinarith

/-- The same genuine K function in logarithmic argument coordinates. -/
def kLog (y u : ℝ) : ℝ := kCosine y (Real.exp u)
def kLogDeriv (y u : ℝ) : ℝ := Real.exp u * kCosineDeriv y (Real.exp u)

lemma hasDerivAt_kLog (y u : ℝ) : HasDerivAt (kLog y) (kLogDeriv y u) u := by
  convert! (hasDerivAt_kCosine y (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u) using 1
  dsimp [kLogDeriv]
  ring

/-- The logarithmic Bessel equation, with its two actual differentiated integral inputs. -/
theorem hasDerivAt_kLogDeriv (y u : ℝ) :
    HasDerivAt (kLogDeriv y) ((Real.exp u ^ 2 - y ^ 2) * kLog y u) u := by
  have h := (Real.hasDerivAt_exp u).mul
    ((hasDerivAt_kCosineDeriv y (Real.exp_pos u)).comp u (Real.hasDerivAt_exp u))
  change HasDerivAt (fun s : ℝ ↦ Real.exp s * kCosineDeriv y (Real.exp s)) _ u
  convert! h using 1
  have hODE := kCosine_bessel_equation y (Real.exp_pos u)
  dsimp [kLog]
  nlinarith

end
end Erdos287.BesselTransform
