import Erdos287.ConductorSplit

/-! Numerical bookkeeping for the explicit sub-square-root prime mean. -/

namespace Erdos287.BombieriVinogradov

open _root_.BombieriVinogradov.WeightedBombieriVinogradov
open _root_.BombieriVinogradov.VaughanMeanValue

theorem small_conductor_power {X d : ℝ} (hX : 1 ≤ X) (hd : d ≤ 1 / 1000) :
    X ^ d * X ^ (31 / 32 : ℝ) ≤ X ^ (1 - d) := by
  rw [← Real.rpow_add (by linarith : 0 < X)]
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

theorem conductor_mean_numerical {X d : ℝ} (hX : 2 ≤ X)
    (hd : 0 < d) (hd' : d ≤ 1 / 1000) (R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hRlo : X ^ d / 2 ≤ R) (hRhi : (R : ℝ) ≤ X ^ d)
    (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d))
    (hsmall : ∀ (q : ℕ) [NeZero q], q ≤ R → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → maximalPsiNorm X χ ≤
        2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) :
    primitiveConductorMean X Q ≤
      3000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (hR.trans hRQ)
  have hQX : (Q : ℝ) ≤ X := hQ.trans <|
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 / 2 - d ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hR.trans hRQ)
  have hlQX : Real.log Q ≤ Real.log X := Real.log_le_log hQpos hQX
  have hL : 1 ≤ 1 + Real.log X := by linarith
  have hL24 : (1 + Real.log X) ^ 2 ≤ (1 + Real.log X) ^ 4 :=
    pow_le_pow_right₀ hL (by norm_num)
  have hlow : (R : ℝ) *
      (2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) ≤
      2000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
    calc
      _ ≤ X ^ d *
          (2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2) := by
        gcongr
      _ = 2000000000000 * (1 + Real.log X) ^ 2 *
          (X ^ d * X ^ (31 / 32 : ℝ)) := by ring
      _ ≤ 2000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
        gcongr
        exact small_conductor_power hX1 hd'
  have hdiv : 2 * X / R ≤ 4 * X ^ (1 - d) := by
    have hr : (0 : ℝ) < R := by exact_mod_cast hR
    calc
      _ ≤ 2 * X / (X ^ d / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hRlo
      _ = 4 * X ^ (1 - d) := by
        rw [Real.rpow_sub hXpos, Real.rpow_one]
        field_simp
        ring
  have h56 : X ^ (5 / 6 : ℝ) ≤ X ^ (1 - d) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hhalf : X ^ (1 / 2 : ℝ) * Q ≤ X ^ (1 - d) := by
    calc
      _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 - d) := by gcongr
      _ = _ := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hterms : 2 * X / R + X ^ (5 / 6 : ℝ) * (2 + Real.log Q) +
      2 * X ^ (1 / 2 : ℝ) * Q ≤ 9 * (1 + Real.log X) * X ^ (1 - d) := by
    have hmid := mul_le_mul_of_nonneg_right h56 (show 0 ≤ 2 + Real.log Q by linarith)
    have hpow : 0 ≤ X ^ (1 - d) := by positivity
    nlinarith [mul_nonneg hlX hpow, mul_le_mul_of_nonneg_right hlQX hpow]
  have hlog : Real.log (X * Q) ^ 3 ≤ 8 * (1 + Real.log X) ^ 3 := by
    rw [Real.log_mul hXpos.ne' hQpos.ne']
    calc
      _ ≤ (2 * (1 + Real.log X)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hlarge : (200000 * Real.log (X * Q) ^ 3) *
      (2 * X / R + X ^ (5 / 6 : ℝ) * (2 + Real.log Q) +
        2 * X ^ (1 / 2 : ℝ) * Q) ≤
      14400000 * (1 + Real.log X) ^ 4 * X ^ (1 - d) := by
    calc
      _ ≤ (200000 * (8 * (1 + Real.log X) ^ 3)) *
          (9 * (1 + Real.log X) * X ^ (1 - d)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hlog (by norm_num)
        · exact hterms
        · positivity
        · positivity
      _ = _ := by ring
  have hm := conductor_mean_split_explicit hX R Q hR hRQ
    (show 0 ≤ 2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 by positivity)
    hsmall
  have hfactor : 0 ≤ (1 + Real.log X) ^ 4 * X ^ (1 - d) := by positivity
  nlinarith

theorem discrepancy_numerical {X d : ℝ} (hX : 2 ≤ X)
    (hd : 0 < d) (Q : ℕ) (hQpos : 1 ≤ Q)
    (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d))
    (hmean : primitiveConductorMean X Q ≤
      3000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d)) :
    averageWeightedDiscrepancy X Q ≤
      4000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) := by
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hQpos' : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQX : (Q : ℝ) ≤ X := hQ.trans <|
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 / 2 - d ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hlX := Real.log_nonneg hX1
  have hlQ := Real.log_nonneg (show (1 : ℝ) ≤ Q by exact_mod_cast hQpos)
  have hlQX := Real.log_le_log hQpos' hQX
  have hL : 1 ≤ 1 + Real.log X := by linarith
  have hpow : 0 ≤ X ^ (1 - d) := by positivity
  have hL28 : (1 + Real.log X) ^ 2 ≤ (1 + Real.log X) ^ 8 :=
    pow_le_pow_right₀ hL (by norm_num)
  have hL68 : (1 + Real.log X) ^ 6 ≤ (1 + Real.log X) ^ 8 :=
    pow_le_pow_right₀ hL (by norm_num)
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hqpower : (Q : ℝ) ≤ X ^ (1 - d) := hQ.trans <|
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have herr : (Q : ℝ) * Real.log Q * Real.log X / Real.log 2 ≤
      2 * (1 + Real.log X) ^ 8 * X ^ (1 - d) := by
    calc
      _ ≤ (X ^ (1 - d) * (1 + Real.log X) * (1 + Real.log X)) / (1 / 2) := by
        apply div_le_div₀ (by positivity) _ (by norm_num) htwo
        gcongr <;> linarith
      _ = 2 * (1 + Real.log X) ^ 2 * X ^ (1 - d) := by ring
      _ ≤ _ := by gcongr
  have hmain : (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q ≤
      3000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d) := by
    calc
      _ ≤ (1 + Real.log X) ^ 2 *
          (3000000000000 * (1 + Real.log X) ^ 4 * X ^ (1 - d)) := by
        apply mul_le_mul
        · gcongr
        · exact hmean
        · exact Finset.sum_nonneg fun q _ => div_nonneg
            (nonprincipalPrimitiveMaximalSum_nonneg X q) (Nat.cast_nonneg _)
        · positivity
      _ = 3000000000000 * (1 + Real.log X) ^ 6 * X ^ (1 - d) := by ring
      _ ≤ _ := by gcongr
  have hred := progression_discrepancy_le_conductor_mean Q hX
  nlinarith

end Erdos287.BombieriVinogradov
