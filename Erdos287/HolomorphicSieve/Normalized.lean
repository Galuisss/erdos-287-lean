module

public import Erdos287.HolomorphicSieve.Parseval

/-! The actual holomorphic coefficients in the DI normalization. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

def normalizedCoefficient {N m : ℕ} (f : Forms N (m + 2)) (n : ℕ) : ℂ :=
  qCoefficient f n / (((4 * Real.pi * n) ^ (((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)

def normalizedCoefficientLinear {N m : ℕ} (n : ℕ) : Forms N (m + 2) →ₗ[ℂ] ℂ where
  toFun f := normalizedCoefficient f n
  map_add' f g := by simp only [normalizedCoefficient, qCoefficient_add, add_div]
  map_smul' c f := by
    simp only [normalizedCoefficient, qCoefficient_smul, smul_eq_mul, RingHom.id_apply]
    ring

lemma normalizedCoefficient_norm_sq {N m : ℕ} (f : Forms N (m + 2)) {n : ℕ} (hn : 0 < n) :
    ‖normalizedCoefficient f n‖ ^ 2 =
      ‖qCoefficient f n‖ ^ 2 / (4 * Real.pi * n) ^ (m + 1) := by
  have hp : (0 : ℝ) < 4 * Real.pi * n := by positivity
  rw [normalizedCoefficient, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _), halfPower_square (m + 1) _ hp]

end

end Erdos287.HolomorphicSieve
