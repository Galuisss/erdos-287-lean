module

public import Erdos287.MaassPoincare.SurfaceFourierRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

noncomputable section

/-- The actual positive-height Euler power solution, embedded in the complex coefficient field. -/
def power (a y : ℝ) : ℂ := (y ^ a : ℝ)

def powerDerivative (a y : ℝ) : ℂ := (a * y ^ (a - 1) : ℝ)

def powerSecond (a y : ℝ) : ℂ := (a * (a - 1) * y ^ (a - 2) : ℝ)

lemma power_hasDerivAt (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (power a) (powerDerivative a y) y :=
  (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).ofReal_comp

lemma powerDerivative_hasDerivAt (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative a) (powerSecond a y) y := by
  have hh := ((Real.hasDerivAt_rpow_const (x := y) (p := a - 1) (Or.inl hy.ne')).const_mul a).ofReal_comp
  simpa only [powerDerivative, powerSecond, show a - 1 - 1 = a - 2 by ring, mul_assoc] using! hh

lemma powerSecond_eq_potential (a : ℝ) {y : ℝ} (hy : 0 < y) :
    powerSecond a y = ((a * (a - 1) / y ^ 2 : ℝ) : ℂ) * power a y := by
  have hp : y ^ (a - 2) = y ^ a / y ^ 2 := by rw [Real.rpow_sub hy, Real.rpow_two]
  simp only [powerSecond, power, hp, Complex.ofReal_mul, Complex.ofReal_div]
  ring

lemma powerDerivative_hasDerivAt_potential (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative a) (((a * (a - 1) / y ^ 2 : ℝ) : ℂ) * power a y) y := by
  rw [← powerSecond_eq_potential a hy]
  exact powerDerivative_hasDerivAt a hy

lemma power_wronskian (a d : ℝ) {y : ℝ} (hy : 0 < y) :
    power a y * powerDerivative d y - powerDerivative a y * power d y =
      ((d - a) * y ^ (a + d - 1) : ℝ) := by
  have h1 : y ^ a * y ^ (d - 1) = y ^ (a + d - 1) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have h2 : y ^ (a - 1) * y ^ d = y ^ (a + d - 1) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  simp only [power, powerDerivative, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  calc
    y ^ a * (d * y ^ (d - 1)) - (a * y ^ (a - 1)) * y ^ d =
      d * (y ^ a * y ^ (d - 1)) - a * (y ^ (a - 1) * y ^ d) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The two genuine zero-mode Euler solutions have the exact nonzero constant Wronskian. -/
lemma fundamental_wronskian (s : ℝ) {y : ℝ} (hy : 0 < y) :
    power (1 / 2 + s) y * powerDerivative (1 / 2 - s) y -
      powerDerivative (1 / 2 + s) y * power (1 / 2 - s) y = (-2 * s : ℝ) := by
  rw [power_wronskian _ _ hy]
  have he : (1 / 2 + s) + (1 / 2 - s) - 1 = (0 : ℝ) := by ring
  rw [he, Real.rpow_zero, mul_one]
  congr 1
  ring

lemma plusDerivative_hasDerivAt (s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative (1 / 2 + s))
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * power (1 / 2 + s) y) y := by
  have he : (1 / 2 + s) * ((1 / 2 + s) - 1) = s ^ 2 - 1 / 4 := by ring
  simpa only [he] using powerDerivative_hasDerivAt_potential (1 / 2 + s) hy

lemma minusDerivative_hasDerivAt (s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative (1 / 2 - s))
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * power (1 / 2 - s) y) y := by
  have he : (1 / 2 - s) * ((1 / 2 - s) - 1) = s ^ 2 - 1 / 4 := by ring
  simpa only [he] using powerDerivative_hasDerivAt_potential (1 / 2 - s) hy

@[simp] lemma power_one (a : ℝ) : power a 1 = 1 := by simp [power]

@[simp] lemma powerDerivative_one (a : ℝ) : powerDerivative a 1 = (a : ℂ) := by simp [powerDerivative]

/-- The exact two-dimensional Euler solution with specified initial data at height one. -/
def initialPlus (s : ℝ) (u v : ℂ) : ℂ := (v - ((1 / 2 - s : ℝ) : ℂ) * u) / ((2 * s : ℝ) : ℂ)

def initialSolution (s : ℝ) (u v : ℂ) (y : ℝ) : ℂ :=
  initialPlus s u v * power (1 / 2 + s) y + (u - initialPlus s u v) * power (1 / 2 - s) y

def initialDerivative (s : ℝ) (u v : ℂ) (y : ℝ) : ℂ :=
  initialPlus s u v * powerDerivative (1 / 2 + s) y +
    (u - initialPlus s u v) * powerDerivative (1 / 2 - s) y

lemma initialSolution_hasDerivAt (s : ℝ) (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (initialSolution s u v) (initialDerivative s u v y) y :=
  ((power_hasDerivAt (1 / 2 + s) hy).const_mul _).add
    ((power_hasDerivAt (1 / 2 - s) hy).const_mul _)

lemma initialDerivative_hasDerivAt (s : ℝ) (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (initialDerivative s u v)
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * initialSolution s u v y) y := by
  convert! ((plusDerivative_hasDerivAt s hy).const_mul (initialPlus s u v)).add
    ((minusDerivative_hasDerivAt s hy).const_mul (u - initialPlus s u v)) using 1
  simp only [initialSolution]
  ring

@[simp] lemma initialSolution_one (s : ℝ) (u v : ℂ) : initialSolution s u v 1 = u := by
  simp only [initialSolution, power_one, mul_one]
  ring

lemma initialDerivative_one {s : ℝ} (hs : s ≠ 0) (u v : ℂ) : initialDerivative s u v 1 = v := by
  simp only [initialDerivative, powerDerivative_one, initialPlus, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  field_simp
  ring

end

end Erdos287.MaassPoincare.ZeroMode
