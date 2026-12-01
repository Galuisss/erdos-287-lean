module

public import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Payment.Envelope

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIISharedPayment_natural_linear {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    P * typeISecondPaymentNaturalGain P₀ P ≤ P₀ := by
  by_cases hh : P ≤ P₀
  · exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le).trans_eq (mul_one P)).trans hh
  have hr : P₀ / P ≤ 1 := (div_le_one hP).mpr (le_of_not_ge hh)
  have hr0 : 0 ≤ P₀ / P := div_nonneg hP₀.le hP.le
  unfold typeISecondPaymentNaturalGain
  rw [min_eq_right (pow_le_one₀ hr0 hr)]
  calc
    _ = P₀ * (P₀ / P) := by field_simp <;> ring
    _ ≤ P₀ * 1 := mul_le_mul_of_nonneg_left hr hP₀.le
    _ = _ := mul_one _

theorem typeIISharedPayment_natural_profile_mass {P₀ P L : ℝ}
    (hP₀ : 0 < P₀) (hP : 0 < P) (hL : 0 < L) (hP₀L : P₀ ≤ L) :
    (P * typeISecondPaymentNaturalGain P₀ P ^ 2) * (1 + P / L) ≤ 2 * P₀ := by
  have hg0 : 0 ≤ typeISecondPaymentNaturalGain P₀ P := by
    unfold typeISecondPaymentNaturalGain
    positivity
  have hm := typeISecondPayment_natural_mass hP₀ hP
  have hl := typeIISharedPayment_natural_linear hP₀ hP
  have hs := pow_le_pow_left₀ (mul_nonneg hP.le hg0) hl 2
  have hPL : P₀ ^ 2 / L ≤ P₀ := by
    apply (div_le_iff₀ hL).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hP₀L hP₀.le]
  calc
    _ = (P * typeISecondPaymentNaturalGain P₀ P ^ 2) +
        (P * typeISecondPaymentNaturalGain P₀ P) ^ 2 / L := by ring
    _ ≤ P₀ + P₀ ^ 2 / L := add_le_add hm (div_le_div_of_nonneg_right hs hL.le)
    _ ≤ _ := by linarith only [hPL]

theorem typeIISharedPayment_frequency_scalar {P₀ P L T Z : ℝ}
    (hP₀ : 0 < P₀) (hP : 0 < P) (hL : 0 < L) (hP₀L : P₀ ≤ L)
    (hT : 0 ≤ T) (hTL : T ≤ L) (hZ : 0 ≤ Z) :
    typeISecondPaymentNaturalGain P₀ P * Real.sqrt (Z * P) *
        Real.sqrt ((1 + P / L) * (1 + T / L)) ≤ 2 * Real.sqrt (Z * P₀) := by
  have hmass := typeIISharedPayment_natural_profile_mass hP₀ hP hL hP₀L
  have hT2 : 1 + T / L ≤ 2 := by
    have hh := (div_le_one hL).mpr hTL
    linarith only [hh]
  have hg : 0 ≤ typeISecondPaymentNaturalGain P₀ P := by
    unfold typeISecondPaymentNaturalGain
    positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hZ hP.le),
    Real.sq_sqrt (by positivity : 0 ≤ (1 + P / L) * (1 + T / L)),
    mul_pow, Real.sq_sqrt (mul_nonneg hZ hP₀.le)]
  calc
    _ = Z * ((P * typeISecondPaymentNaturalGain P₀ P ^ 2) * (1 + P / L)) *
        (1 + T / L) := by ring
    _ ≤ Z * (2 * P₀) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hmass hZ
      · exact hT2
      · positivity
      · positivity
    _ = _ := by ring

end Erdos287.PairPrimeMoment
