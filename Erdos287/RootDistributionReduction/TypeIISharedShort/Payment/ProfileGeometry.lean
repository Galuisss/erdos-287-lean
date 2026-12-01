module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Payment.ProfileScalar
public import Erdos287.RootDistributionReduction.TypeIISharedShort.Payment.GainGeometry

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIISharedPayment_sqrt_profile_identity {v D C : ℝ}
    (hv : 0 ≤ v) (hD : 0 < D) (hC : 0 ≤ C) :
    D * Real.sqrt (v * (2 * v * C / D)) = v * Real.sqrt (2 * D * C) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ v * (2 * v * C / D)),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * D * C)]
  field_simp <;> ring

theorem typeIISharedPayment_profile_factor {U v D C P T : ℝ}
    (hU : 0 < U) (hv : 0 < v) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hT : 0 ≤ T) (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v) :
    D * U * typeISecondPaymentNaturalGain (2 * v * C / D) P * Real.sqrt (v * P) *
        Real.sqrt ((1 + P / (U * v)) * (1 + T / (U * v))) ≤
      2 * U * v * Real.sqrt (2 * D * C) := by
  have hh := typeIISharedPayment_frequency_scalar (show 0 < 2 * v * C / D by positivity)
    hP (mul_pos hU hv) hP₀L hT hTL hv.le
  calc
    _ = (D * U) * (typeISecondPaymentNaturalGain (2 * v * C / D) P * Real.sqrt (v * P) *
        Real.sqrt ((1 + P / (U * v)) * (1 + T / (U * v)))) := by ring
    _ ≤ (D * U) * (2 * Real.sqrt (v * (2 * v * C / D))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 2 * U * (D * Real.sqrt (v * (2 * v * C / D))) := by ring
    _ = _ := by rw [typeIISharedPayment_sqrt_profile_identity hv.le hD hC.le]; ring

theorem typeIISharedPayment_physical_factor {Q R V U v D C P T b G : ℝ}
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 < V) (hU : 0 < U) (hv : 0 < v)
    (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 ≤ T) (hb : 1 ≤ b)
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUu : U ≤ b * Q * V ^ 2) (hvu : v ≤ b * Q) (hDu : D ≤ b * R)
    (hCu : C ≤ b * R * V) (hG : 0 ≤ G)
    (hGain : G ≤ b * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) :
    D * U * typeISecondPaymentNaturalGain (2 * v * C / D) P * Real.sqrt (v * P) *
        Real.sqrt ((1 + P / (U * v)) * (1 + T / (U * v))) * G ≤
      4 * b ^ 4 * Q ^ 2 * R * V ^ (5 / 2 : ℝ) *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hsqrt : Real.sqrt (2 * D * C) ≤ 2 * b * R * Real.sqrt V := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hV.le]
    have hh := mul_le_mul hDu hCu hC.le (by positivity : 0 ≤ b * R)
    nlinarith only [hh, mul_nonneg (sq_nonneg (b * R)) hV.le]
  have hp := typeIISharedPayment_profile_factor hU hv hD hC hP hT hTL hP₀L
  have he : V ^ (2 : ℕ) * Real.sqrt V = V ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast V 2, ← Real.rpow_add hV]
    norm_num
  calc
    _ ≤ (2 * U * v * Real.sqrt (2 * D * C)) * G := mul_le_mul_of_nonneg_right hp hG
    _ ≤ (2 * (b * Q * V ^ 2) * (b * Q) * (2 * b * R * Real.sqrt V)) *
        (b * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) := by
      apply mul_le_mul
      · gcongr
      · exact hGain
      · positivity
      · positivity
    _ = (4 * b ^ 4 * Q ^ 2 * R) * (V ^ (2 : ℕ) * Real.sqrt V) *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by ring
    _ = _ := by rw [he]

end Erdos287.PairPrimeMoment
