module

public import Erdos287.MaassPoincare.CuspInfinity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

/-- The true width-one horizontal coordinate at height `y`. -/
def horocyclePoint (x y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩

@[simp] lemma horocyclePoint_im (x y : ℝ) (hy : 0 < y) :
    (horocyclePoint x y hy).im = y := rfl

@[simp] lemma horocyclePoint_re (x y : ℝ) (hy : 0 < y) :
    (horocyclePoint x y hy).re = x := rfl

/-- The integral Fourier phase in the horizontal coordinate. -/
def phase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (x : ℂ))

lemma phase_mul (n m : ℤ) (x : ℝ) : phase n x * phase m x = phase (n + m) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_add_int (n k : ℤ) (x : ℝ) : phase n (x + k) = phase n x := by
  unfold phase
  have he : (n : ℂ) * (2 * Real.pi * Complex.I) * ((x + k : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (x : ℂ) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma horocyclePoint_add_int (k : ℤ) (x y : ℝ) (hy : 0 < y) :
    horocyclePoint (x + k) y hy = (k : ℝ) +ᵥ horocyclePoint x y hy := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [horocyclePoint, UpperHalfPlane.coe_vadd, add_comm]

lemma integral_phase (n : ℤ) :
    (∫ x in (0 : ℝ)..1, phase n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [phase]
  · simp only [hn, ↓reduceIte]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (n : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
      exact mul_ne_zero hn' (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    unfold phase
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.exp_int_mul_two_pi_mul_I,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- Fourier coefficients of the actual horizontal seed with the width-one normalization. -/
lemma integral_seed_phase (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, seed n φ (horocyclePoint x y hy) * phase (-m) x) =
      if m = n then φ y else 0 := by
  have he : (fun x => seed n φ (horocyclePoint x y hy) * phase (-m) x) =
      fun x => φ y * phase (n + -m) x := by
    funext x
    change φ y * phase n x * phase (-m) x = φ y * phase (n + -m) x
    rw [mul_assoc, phase_mul]
  rw [he, intervalIntegral.integral_const_mul, integral_phase]
  by_cases hmn : m = n
  · subst m
    simp
  · have hne : n + -m ≠ 0 := by omega
    simp [hmn, hne]

/-- Exact Fourier diagonal of the full Poincaré series above its geometric support threshold. -/
lemma integral_series_phase_of_high {N : ℕ} (hN : 0 < N) (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) (hhigh : 1 < b * ((N : ℝ) ^ 2 * y)) :
    (∫ x in (0 : ℝ)..1, series N n φ (horocyclePoint x y hy) * phase (-m) x) =
      if m = n then φ y else 0 := by
  have he : (fun x => series N n φ (horocyclePoint x y hy) * phase (-m) x) =
      fun x => seed n φ (horocyclePoint x y hy) * phase (-m) x := by
    funext x
    rw [series_eq_seed_of_high hN n φ hb hφ (horocyclePoint x y hy)
      (by simpa only [horocyclePoint_im] using hhigh)]
  rw [he]
  exact integral_seed_phase n m φ hy

end

end Erdos287.MaassPoincare
