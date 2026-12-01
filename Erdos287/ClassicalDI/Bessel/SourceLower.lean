import Erdos287.ClassicalDI.Bessel.LogAverage
import Erdos287.BesselOrder.TestSupport

/-! The actual DI (1.22) transform on the exceptional path.

Normalization: Deshouillers–Iwaniec, Invent. Math. 70 (1982), p. 228, (1.22).
https://images.sub.uni-goettingen.de/iiif/image/gdz:PPN356556735_0070:00000252/full/1600,/0/default.jpg
-/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Erdos287.BesselOrder
open scoped Topology

/-- DI (1.22), using the native Bessel function and the exact factor `π/(2i sinh πt)`. -/
def sameSignTransformReal (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
    ∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
        (2 * Complex.I) * (g x / x : ℂ)

/-- The real value of the same transform on `t = ir`; its sign is negative. -/
def exceptionalTransform (Y r : ℝ) : ℝ :=
  -(Real.pi / (2 * Real.sin (Real.pi * r))) * logAverage Y (besselDifference r)

lemma sin_exceptional_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    0 < Real.sin (Real.pi * r) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma besselDifference_eq_ofReal {x r : ℝ} (hx : 0 < x)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x =
      (besselDifference r x : ℂ) := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  unfold besselDifference
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simp

/-- Exact specialization of the original complex DI integral, including its negative sign. -/
theorem sameSignTransformReal_exceptional {Y r : ℝ} (hY : 0 < Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sameSignTransformReal (phi Y) ((r : ℂ) * Complex.I) = (exceptionalTransform Y r : ℂ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  rw [sameSignTransformReal, hord₁, hord₂, hsinh]
  have hint : (∫ x in Ioi (0 : ℝ),
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x) /
        (2 * Complex.I) * (phi Y x / x : ℂ)) =
      ((∫ x in Ioi (0 : ℝ), phi Y x / x * besselDifference r x : ℝ) : ℂ) /
        (2 * Complex.I) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ),
          ((phi Y x / x * besselDifference r x : ℝ) : ℂ) / (2 * Complex.I) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [besselDifference_eq_ofReal (show 0 < x from hx) hr.le hr']
        push_cast
        ring
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const]
        congr 1
        convert! integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun x ↦ phi Y x * x⁻¹ * besselDifference r x) using 1
  rw [hint, exceptionalTransform, logAverage_eq_integral hY]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

/-- The magnitude lower bound, with slack relative to the exact DI factor. -/
theorem neg_exceptionalTransform_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -exceptionalTransform Y r := by
  have hs := sin_exceptional_pos hr hr'
  have hcoef : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  have hc : (1 / 2 : ℝ) ≤ Real.pi / (2 * Real.sin (Real.pi * r)) * r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi * r by positivity)]
  have hlow := logAverage_besselDifference_lower hY hr.le hr'
  have hm := mul_le_mul_of_nonneg_left hlow hcoef.le
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  have hmc := mul_le_mul_of_nonneg_right hc hp.le
  unfold exceptionalTransform
  nlinarith

theorem exceptionalTransform_neg {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : exceptionalTransform Y r < 0 := by
  have h := neg_exceptionalTransform_lower hY hr hr'
  have hp : 0 < Y ^ (2 * r) := Real.rpow_pos_of_pos (by linarith) _
  linarith

/-- Uniform sign and the source's explicit lower bound for the actual transform. -/
theorem sameSignTransformReal_exceptional_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    (sameSignTransformReal (phi Y) ((r : ℂ) * Complex.I)).re < 0 ∧
      Y ^ (2 * r) / 16 ≤ ‖sameSignTransformReal (phi Y) ((r : ℂ) * Complex.I)‖ := by
  rw [sameSignTransformReal_exceptional (by linarith) hr hr']
  constructor
  · exact exceptionalTransform_neg hY hr hr'
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (exceptionalTransform_neg hY hr hr')]
    exact neg_exceptionalTransform_lower hY hr hr'

/-- The additional spectral denominator in DI (1.19). -/
def sameSignSpectralWeight (g : ℝ → ℝ) (t : ℂ) : ℂ :=
  sameSignTransformReal g t / Complex.cosh ((Real.pi : ℂ) * t)

lemma cos_exceptional_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    0 < Real.cos (Real.pi * r) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

/-- The same sign and bound hold after the exact positive spectral denominator. -/
theorem sameSignSpectralWeight_exceptional_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    (sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)).re < 0 ∧
      Y ^ (2 * r) / 16 ≤ ‖sameSignSpectralWeight (phi Y) ((r : ℂ) * Complex.I)‖ := by
  have hc := cos_exceptional_pos hr.le hr'
  have ht := exceptionalTransform_neg hY hr hr'
  have hcosh : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.cos (Real.pi * r) : ℂ) := by
    rw [← mul_assoc, Complex.cosh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  rw [sameSignSpectralWeight, sameSignTransformReal_exceptional (by linarith) hr hr', hcosh,
    ← Complex.ofReal_div]
  constructor
  · change exceptionalTransform Y r / Real.cos (Real.pi * r) < 0
    exact div_neg_of_neg_of_pos ht hc
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos ht hc)]
    have hlo := neg_exceptionalTransform_lower hY hr hr'
    have hle : -exceptionalTransform Y r ≤ -exceptionalTransform Y r / Real.cos (Real.pi * r) := by
      apply (le_div_iff₀ hc).mpr
      have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * r)) (by linarith : 0 ≤ -exceptionalTransform Y r)
      simpa using hh
    rw [← neg_div]
    exact hlo.trans hle

end
end Erdos287.ClassicalDI.Bessel
