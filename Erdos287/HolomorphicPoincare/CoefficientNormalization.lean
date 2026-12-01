module

public import Erdos287.HolomorphicSieve.Normalized

/-! Exact real and complex normalization factors for the native Petersson Fourier coefficients. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve
open scoped ComplexConjugate

def spectralCoefficient {N k : ℕ} (f : Forms N k) (n : ℕ) : ℂ :=
  qCoefficient f n / (((4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)

lemma spectralCoefficient_eq_normalizedCoefficient {N k : ℕ} (f : Forms N (k + 2)) (n : ℕ) :
    spectralCoefficient f n = normalizedCoefficient f n := by
  simp only [spectralCoefficient, normalizedCoefficient]
  congr 4

lemma rpow_ratio_scale (p : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (B / A) ^ ((p : ℝ) / 2) / B ^ p =
      1 / (A ^ ((p : ℝ) / 2) * B ^ ((p : ℝ) / 2)) := by
  have hAn : A ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hBn : B ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  rw [Real.div_rpow hB.le hA.le, ← halfPower_square p B hB]
  field_simp

lemma fourier_ratio_scale (p : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    (m / n) ^ ((p : ℝ) / 2) / (4 * Real.pi * m) ^ p =
      1 / ((4 * Real.pi * n) ^ ((p : ℝ) / 2) * (4 * Real.pi * m) ^ ((p : ℝ) / 2)) := by
  have he : (4 * Real.pi * m) / (4 * Real.pi * n) = m / n := by
    field_simp
  rw [← he]
  exact rpow_ratio_scale p (by positivity) (by positivity)

theorem spectralCoefficient_normalization {N k n m : ℕ} (f : Forms N k)
    (hn : 0 < n) (hm : 0 < m) (G : ℝ) :
    (G : ℂ) * (spectralCoefficient f n * conj (spectralCoefficient f m)) =
      ((((m : ℝ) / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((G / (4 * Real.pi * m) ^ (k - 1) : ℝ) : ℂ) *
          (qCoefficient f n * conj (qCoefficient f m)) := by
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
            (qCoefficient f n * conj (qCoefficient f m)) := by ring
    _ = _ := by rw [← he]; ring

end

end Erdos287.HolomorphicPoincare
