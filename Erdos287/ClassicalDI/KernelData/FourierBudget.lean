import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ClassicalDI.KernelData.DerivativeBudget
import Erdos287.ClassicalDI.KernelData.Coefficients.NumericalBudget

namespace Erdos287.ClassicalDI.KernelData

noncomputable section

open Erdos287.KernelIntegrals MeasureTheory

attribute [local irreducible] sieveDimension M0

private theorem derivativeOrder_le : Integrals.kernelDerivativeOrder ≤ 60 * sieveDimension + 60 :=
  derivativeOrder_eq.le

private theorem derivativeOrder_add_one_le : Integrals.kernelDerivativeOrder + 1 ≤ 61 * sieveDimension := by
  have h := derivativeOrder_le
  have hk := sieveDimension_ge_kernel_bound
  omega

private theorem cutoffDerivativeBase_le : Coefficients.cutoffDerivativeBase ≤ (sieveDimension : ℝ) ^ 2 := by
  have h : (Integrals.kernelDerivativeOrder : ℝ) ≤ 60 * (sieveDimension : ℝ) + 60 := by
    exact_mod_cast derivativeOrder_le
  have hk : (400000001 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_ge_kernel_bound
  change 4 * (Integrals.kernelDerivativeOrder : ℝ) + 4 ≤ _
  nlinarith [sq_nonneg ((sieveDimension : ℝ) - 241)]

private theorem order_power_exponent_le_sq (k r : ℕ) (hk : 400000001 ≤ k)
    (hr : r ≤ 61 * k) : 17 * r + 5 ≤ k ^ 2 := by
  have hlarge : 1038 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left k hlarge
  nlinarith

theorem sieve_fourierDecayBudget_le_power (j : Fin sieveDimension) {r : ℕ}
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    Coefficients.fourierDecayBudget kernelH j r ≤ (sieveDimension : ℝ) ^ (17 * r + 5) := by
  have hk : (400000001 : ℝ) ≤ sieveDimension := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hkpos : (0 : ℝ) < sieveDimension := by linarith
  have hlam : 0 < kernelLambda := lt_trans (by norm_num) kernelLambda_gt
  have hkh : (sieveDimension : ℝ) * kernelH ≤ 1 := by
    calc
      _ = 9 * δ / (10 * kernelLambda) := by
        unfold kernelH KernelIntegrals.kernelScale kernelLambda
        have hlog : Real.log (sieveDimension : ℝ) ≠ 0 := hlam.ne'
        field_simp [hkpos.ne', hlog]
      _ ≤ 1 := by
        apply (div_le_one (by positivity : 0 < 10 * kernelLambda)).mpr
        norm_num [δ]
        linarith [kernelLambda_gt]
  have hh1 : kernelH ≤ 1 := by nlinarith [kernelH_pos]
  have hj : (j : ℝ) + 1 ≤ sieveDimension := by exact_mod_cast j.isLt
  have hupper : kernelH * ((j : ℝ) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hj kernelH_pos.le).trans (by simpa [mul_comm] using hkh)
  have hmass : 2 * kernelH * ((j : ℝ) + 2) ≤ (sieveDimension : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((sieveDimension : ℝ) - 2)]
  have hwidth : kernelH * ((j : ℝ) + 1) + kernelH / 2 ≤ sieveDimension := by linarith
  have hH : |kernelH⁻¹| ≤ (sieveDimension : ℝ) ^ 3 := by
    rw [abs_of_pos (inv_pos.mpr kernelH_pos)]
    exact kernelH_inv_lt.le
  have hB : Coefficients.cutoffDerivativeBase ≤ (sieveDimension : ℝ) ^ 2 :=
    cutoffDerivativeBase_le
  have hr' : (r : ℝ) ≤ (sieveDimension : ℝ) ^ 2 := by
    have hm : Integrals.kernelDerivativeOrder + 1 ≤ 61 * sieveDimension :=
      derivativeOrder_add_one_le
    have hrc : (r : ℝ) ≤ 61 * (sieveDimension : ℝ) := by exact_mod_cast hr.trans hm
    nlinarith [sq_nonneg ((sieveDimension : ℝ) - 61)]
  exact Coefficients.fourierBudget_le_power (by linarith) hB kernelH_pos hH hmass hupper hwidth hr'

private theorem dimension_power_le_fourier_budget (k : ℕ) {a : ℕ} (ha : a ≤ k ^ 2) :
    (k : ℝ) ^ a ≤ (2 : ℝ) ^ (k ^ 3) := by
  have htwo : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self.le
  calc
    _ ≤ ((2 : ℝ) ^ k) ^ a := pow_le_pow_left₀ (Nat.cast_nonneg _) htwo _
    _ = (2 : ℝ) ^ (k * a) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc
        k * a ≤ k * k ^ 2 := Nat.mul_le_mul_left _ ha
        _ = k ^ 3 := by ring

theorem sieve_fourierDecayBudget_le (j : Fin sieveDimension) {r : ℕ}
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    Coefficients.fourierDecayBudget kernelH j r ≤ (2 : ℝ) ^ (sieveDimension ^ 3) := by
  apply (sieve_fourierDecayBudget_le_power j hr).trans
  apply dimension_power_le_fourier_budget
  exact order_power_exponent_le_sq sieveDimension r sieveDimension_ge_kernel_bound
    (hr.trans (derivativeOrder_add_one_le))

theorem sieve_mellinCoefficient_decay (j : Fin sieveDimension) (s : ℝ) :
    ‖Coefficients.mellinCoefficient kernelH j s‖ ≤
      (2 : ℝ) ^ (sieveDimension ^ 3) / (1 + |s|) ^ Integrals.kernelDerivativeOrder := by
  exact (Coefficients.mellinCoefficient_decay kernelH_pos j Integrals.kernelDerivativeOrder (by omega) s).trans
    (div_le_div_of_nonneg_right (sieve_fourierDecayBudget_le j (by omega)) (by positivity))

theorem sieve_mellinCoefficient_l1_bound (j : Fin sieveDimension) :
    (∫ s, ‖Coefficients.mellinCoefficient kernelH j s‖) ≤ (2 : ℝ) ^ (sieveDimension ^ 3) := by
  apply (Coefficients.mellinCoefficient_l1_bound kernelH_pos j).trans
  have hk : (400000001 : ℝ) ≤ sieveDimension := by
    exact_mod_cast sieveDimension_ge_kernel_bound
  have hm : 2 ≤ Integrals.kernelDerivativeOrder + 1 := by
    have hmpos : 60 ≤ Integrals.kernelDerivativeOrder := by
      have heq : Integrals.kernelDerivativeOrder = 60 * sieveDimension + 60 := derivativeOrder_eq
      omega
    omega
  calc
    Real.pi * Coefficients.fourierDecayBudget kernelH j 2 ≤
        (sieveDimension : ℝ) * (sieveDimension : ℝ) ^ 39 := by
      apply mul_le_mul
      · linarith [Real.pi_lt_four]
      · exact sieve_fourierDecayBudget_le_power j hm
      · exact Coefficients.fourierDecayBudget_nonneg kernelH_pos j 2
      · linarith
    _ = (sieveDimension : ℝ) ^ 40 := (pow_succ' _ _).symm
    _ ≤ _ := dimension_power_le_fourier_budget sieveDimension (by
      have hlarge : 40 ≤ sieveDimension := Nat.le_trans (by decide : 40 ≤ 400000001) sieveDimension_ge_kernel_bound
      have hsq : sieveDimension ≤ sieveDimension ^ 2 := Nat.le_self_pow (by decide) sieveDimension
      exact hlarge.trans hsq)

end

end Erdos287.ClassicalDI.KernelData
