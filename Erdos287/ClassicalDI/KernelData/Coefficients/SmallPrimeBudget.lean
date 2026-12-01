import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrimeInversion

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Erdos287.KernelIntegrals

private theorem smallProfileL1Budget_le_power {h K : ℝ} (hh : 0 < h) (hK : 26 ≤ K)
    (hwidth : 2 * h + h / 2 ≤ 1) (hupper : 2 * h ≤ 1)
    (hH : |h⁻¹| ≤ K ^ 3) (hB : cutoffDerivativeBase ≤ K ^ 2) (r : ℕ) :
    smallProfileL1Budget h r ≤ K ^ (7 * r + 1) := by
  have hsmall0 := smallProfileDerivativeBase_nonneg h
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hbase : 2 * (1 + smallProfileDerivativeBase h) ≤ K ^ 7 := by
    have hm := mul_le_mul hH hB (by linarith [cutoffDerivativeBase_ge_one] : 0 ≤ cutoffDerivativeBase) (by positivity : 0 ≤ K ^ 3)
    have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK1
    have hK2 : 18 ≤ K ^ 2 := by nlinarith
    calc
      _ ≤ 18 * K ^ 5 := by unfold smallProfileDerivativeBase; nlinarith [show K ^ 3 * K ^ 2 = K ^ 5 by ring]
      _ ≤ K ^ 2 * K ^ 5 := mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = _ := by ring
  have he : Real.exp (2 * h) ≤ K :=
    (Real.exp_le_exp.mpr hupper).trans (Real.exp_one_lt_three.le.trans (by linarith))
  unfold smallProfileL1Budget smallExpDerivativeBudget
  calc
    _ ≤ 1 * (K * (K ^ 7) ^ r) := by
      apply mul_le_mul hwidth (mul_le_mul he (pow_le_pow_left₀ (by linarith [smallProfileDerivativeBase_nonneg h]) hbase r)
        (by positivity) hK0) (by positivity) (by positivity)
    _ = _ := by rw [one_mul, ← pow_mul, ← pow_succ']

theorem smallFourierDecayBudget_le_power {h K : ℝ} (hh : 0 < h) (hK : 26 ≤ K)
    (hwidth : 2 * h + h / 2 ≤ 1) (hupper : 2 * h ≤ 1)
    (hH : |h⁻¹| ≤ K ^ 3) (hB : cutoffDerivativeBase ≤ K ^ 2) (r : ℕ) :
    smallFourierDecayBudget h r ≤ K ^ (8 * r + 2) := by
  have hsmall0 := smallProfileDerivativeBase_nonneg h
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hL0 : smallProfileL1Budget h 0 ≤ K := by
    simpa using smallProfileL1Budget_le_power hh hK hwidth hupper hH hB 0
  have hLr := smallProfileL1Budget_le_power hh hK hwidth hupper hH hB r
  have hfirst : (2 * Real.pi) ^ r * smallProfileL1Budget h 0 ≤ K ^ (7 * r + 1) := by
    calc
      _ ≤ K ^ r * K := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ K) r)
        hL0 (smallProfileL1Budget_nonneg hh 0) (by positivity)
      _ = K ^ (r + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
  have hL00 := smallProfileL1Budget_nonneg hh 0
  have hLr0 := smallProfileL1Budget_nonneg hh r
  unfold smallFourierDecayBudget
  calc
    _ ≤ K ^ r * (K * K ^ (7 * r + 1)) := by
      apply mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 2 ≤ K) r)
        (by nlinarith [show 0 ≤ K ^ (7 * r + 1) by positivity])
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ', ← pow_add]; congr 1; omega

theorem smallPrimeMellinDensity_weighted_integrable {a : ℝ} (ha : 0 < a) (r : ℕ)
    (hr : r + 2 ≤ Integrals.kernelDerivativeOrder + 1) :
    Integrable (fun s : ℝ ↦ (1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) := by
  have hc : Continuous (fun s : ℝ ↦ (1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) :=
    (by fun_prop : Continuous (fun s : ℝ ↦ (1 + |s|) ^ r)).mul
      (((smallPrimeMellinCoefficient_continuous ha).comp continuous_neg).norm)
  apply (integrable_inv_one_add_sq.const_mul (smallFourierDecayBudget a (r + 2))).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖)]
  have hb := smallPrimeMellinCoefficient_weighted_bound ha (r + 2) hr (-s)
  simp only [abs_neg] at hb
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hden : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  calc
    _ ≤ ((1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) * (1 + |s|) ^ 2 :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (1 + |s|) ^ (r + 2) * ‖smallPrimeMellinCoefficient a (-s)‖ := by
      rw [pow_add]
      unfold smallPrimeMellinDensity
      ring
    _ ≤ _ := hb

theorem smallPrimeMellinDensity_weighted_l1_bound {a : ℝ} (ha : 0 < a) (r : ℕ)
    (hr : r + 2 ≤ Integrals.kernelDerivativeOrder + 1) :
    (∫ s : ℝ, (1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) ≤ Real.pi * smallFourierDecayBudget a (r + 2) := by
  have hc : Continuous (fun s : ℝ ↦ (1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) :=
    (by fun_prop : Continuous (fun s : ℝ ↦ (1 + |s|) ^ r)).mul
      (((smallPrimeMellinCoefficient_continuous ha).comp continuous_neg).norm)
  calc
    _ ≤ ∫ s : ℝ, smallFourierDecayBudget a (r + 2) * (1 + s ^ 2)⁻¹ := by
      apply integral_mono (smallPrimeMellinDensity_weighted_integrable ha r hr)
        (integrable_inv_one_add_sq.const_mul _)
      intro s
      have hb := smallPrimeMellinCoefficient_weighted_bound ha (r + 2) hr (-s)
      simp only [abs_neg] at hb
      apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
      have hden : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
      calc
        _ ≤ ((1 + |s|) ^ r * ‖smallPrimeMellinDensity a s‖) * (1 + |s|) ^ 2 :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (1 + |s|) ^ (r + 2) * ‖smallPrimeMellinCoefficient a (-s)‖ := by
          rw [pow_add]
          unfold smallPrimeMellinDensity
          ring
        _ ≤ _ := hb
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

theorem smallPrimeMellinDensity_mass {a : ℝ} (ha : 0 < a) : (∫ s, smallPrimeMellinDensity a s) = 1 := by
  have hi := smallPrimeProfile_mellin_inverse ha 0
  simp only [mellinExponential, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hi
  rw [smallPrimeProfile_eq_one ha le_rfl ha.le, Complex.ofReal_one] at hi
  exact hi.symm

end

end Erdos287.ClassicalDI.KernelData.Coefficients
