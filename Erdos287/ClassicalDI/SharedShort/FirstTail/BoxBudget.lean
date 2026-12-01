import Erdos287.ClassicalDI.Dispersion.SharedSource
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.BoxBudget

namespace Erdos287.ClassicalDI.SharedShort

noncomputable section

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.zeroModeFixedModulus

theorem actual_frequency_box_budget_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {Qcap Rcap Scap : ℝ}
    (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQ : Qcap ≤ N ^ (1 / 10 : ℝ)) (hR : Rcap ≤ N ^ (1 / 2 : ℝ))
    (hS : Scap ≤ N ^ (1 / 2 : ℝ)) :
    (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2 ≤ N ^ (2 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hfixed : (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) ≤ N ^ DITail.omega := by
    simpa only [Dispersion.zeroModeFixedModulus, Nat.cast_mul, DITail.omega] using Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  calc
    _ ≤ N ^ DITail.omega * N ^ (1 / 2 : ℝ) *
        (N ^ (1 / 10 : ℝ)) ^ (2 : ℕ) * (N ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      apply mul_le_mul
      · exact mul_le_mul (mul_le_mul hfixed hS hS0 (by positivity))
          (pow_le_pow_left₀ hQ0 hQ 2) (sq_nonneg _) (by positivity)
      · exact pow_le_pow_left₀ hR0 hR 2
      · exact sq_nonneg _
      · positivity
    _ = N ^ (DITail.omega + 17 / 10 : ℝ) := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hN0.le,
        ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])
    _ = _ := Real.rpow_natCast N 2

end
end Erdos287.ClassicalDI.SharedShort
