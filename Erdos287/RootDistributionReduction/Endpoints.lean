import Erdos287.RootDistributionReduction.FixedScale
import Erdos287.RootDistributionReduction.LabelBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem primeForm_endpoint_bounds_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {T : ℕ}
    (hTN : (T : ℝ) ≤ 10 * N) :
    (A.primeForm i T : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hfixed := fixed_scale_tiny_M26 A hD hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hDWk := mul_le_mul hW1 hk1 (by norm_num) (by positivity)
  have hmult := mul_le_mul_of_nonneg_left hDWk (by positivity : (0 : ℝ) ≤ A.modulus)
  have hfactor : 11 * (A.modulus : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    nlinarith only [hfixed, hmult, hD1, show (11 : ℝ) ≤ 10 ^ 100 by norm_num]
  have hprod := mul_le_mul hiD hTN (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ A.modulus)
  have hmain : (A.primeForm i T : ℝ) ≤ 11 * A.modulus * N := by
    change ((A.primeSlopes i * T + 1 : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith only [hprod, hD1, hN1]
  calc
    _ ≤ 11 * A.modulus * N := hmain
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N := mul_le_mul_of_nonneg_right hfactor hN0.le
    _ = N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = N ^ (1 / (10 : ℝ) ^ 18 + 1) := (Real.rpow_add hN0 _ _).symm
    _ = _ := by congr 1; ring

theorem primeForm_cube_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {T : ℕ} (hTN : (T : ℝ) ≤ 10 * N) :
    (A.primeForm i T : ℝ) ≤ N ^ (3 : ℕ) := by
  calc
    _ ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) := primeForm_endpoint_bounds_M26 A hD hN i hTN
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)
    _ = N ^ (3 : ℕ) := Real.rpow_natCast N 3

theorem fullBVProgressionError_endpoint_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {T : ℕ} (hNT : N ≤ T) (hTN : (T : ℝ) ≤ 10 * N) :
    fullBVProgressionError A e N hN L R (A.primeForm (e (.inl 0)) T) ≤ N ^ (1 - WeightedBV.bvMargin / 16) := by
  have hNX : N ≤ (A.primeForm (e (.inl 0)) T : ℝ) := hNT.trans
    (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) T).le)
  have he := fullBVProgressionError_M26 A e hD hN L R hNX
  have hupper := primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hTN
  calc
    _ ≤ (A.primeForm (e (.inl 0)) T : ℝ) ^ (1 - WeightedBV.bvMargin / 8) := he
    _ ≤ (N ^ (1 + 1 / (10 : ℝ) ^ 18)) ^ (1 - WeightedBV.bvMargin / 8) :=
      Real.rpow_le_rpow (by positivity) hupper (by norm_num [WeightedBV.bvMargin])
    _ = N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 8)) :=
      (Real.rpow_mul (pos_of_M26_quarter_le hN).le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [WeightedBV.bvMargin])

end

end Erdos287.PairPrimeMoment
