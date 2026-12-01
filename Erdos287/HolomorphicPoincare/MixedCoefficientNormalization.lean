module

public import Erdos287.HolomorphicPoincare.CoefficientNormalization

/-! Exact native Fourier normalization for the two different cusp columns. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve
open scoped ComplexConjugate

theorem spectralCoefficient_cross_normalization {N k n m : ℕ} (f g : Forms N k)
    (hn : 0 < n) (hm : 0 < m) (G : ℝ) :
    (G : ℂ) * (spectralCoefficient f n * conj (spectralCoefficient g m)) =
      ((((m : ℝ) / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((G / (4 * Real.pi * m) ^ (k - 1) : ℝ) : ℂ) *
          (qCoefficient f n * conj (qCoefficient g m)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he := congrArg Complex.ofReal (fourier_ratio_scale (k - 1) hnR hmR)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one] at he
  unfold spectralCoefficient
  simp only [map_div₀, Complex.conj_ofReal]
  rw [Complex.ofReal_div]
  calc
    _ = (G : ℂ) * (1 /
        ((((4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((4 * Real.pi * m) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))) *
            (qCoefficient f n * conj (qCoefficient g m)) := by ring
    _ = _ := by rw [← he]; ring

end
end Erdos287.HolomorphicPoincare
