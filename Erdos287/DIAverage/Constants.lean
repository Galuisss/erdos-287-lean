module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Explicit constants for the complete averaged DI block. -/

@[expose] public section

namespace Erdos287.DIAverage

noncomputable def averagedScalarBudget (U L Q Y D d F A B G : ℝ) : ℝ :=
  (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) * G) *
    Real.sqrt (2 * D ^ 2 * U *
      (Real.exp 4300000 * F * (1 + Real.log (2 * L)) ^ 2 * L * A)) *
    Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / L) * B)

lemma averaged_squared_constant_bound :
    (2 * Real.exp 200) ^ 2 * 4 * Real.exp 4300000 * (Real.exp 301000 + 100000000) ≤
      (Real.exp 3000000) ^ 2 := by
  have h0 : (150501 : ℝ) ≤ Real.exp 150500 := by linarith [Real.add_one_le_exp (150500 : ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150501) h0 2
  have heq : Real.exp (150500 : ℝ) ^ 2 = Real.exp 301000 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [heq] at hs
  have hE : (100000000 : ℝ) ≤ Real.exp 301000 := by norm_num at hs; linarith
  have hC : Real.exp 301000 + 100000000 ≤ Real.exp 301002 := by
    have ht : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hh := mul_le_mul_of_nonneg_right ht (Real.exp_pos 301000).le
    rw [← Real.exp_add] at hh
    norm_num at hh
    linarith
  have h16 : (16 : ℝ) ≤ Real.exp 1398598 := by linarith [Real.add_one_le_exp (1398598 : ℝ)]
  calc
    _ ≤ (2 * Real.exp 200) ^ 2 * 4 * Real.exp 4300000 * Real.exp 301002 :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 16 * Real.exp 4601402 := by
      calc
        _ = 16 * (Real.exp 200 * Real.exp 200 * Real.exp 4300000 * Real.exp 301002) := by ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ Real.exp 1398598 * Real.exp 4601402 := mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
    _ = (Real.exp 3000000) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      norm_num

theorem averagedScalarBudget_bound {U V L P Q Y D d F A B G : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hL : L = U * V) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hY : 1 ≤ Y) (hD : 0 ≤ D) (hd : 0 ≤ d) (hF : 1 ≤ F)
    (hA : 0 ≤ A) (hAP : A ≤ 2 * P) (hB : 0 ≤ B) (hG : 1 ≤ G) :
    averagedScalarBudget U L Q Y D d F A B G ≤
      Real.exp 3000000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * L)) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / L) * (1 + Q / L)) *
          Real.sqrt B * Real.sqrt F * G := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hF0 := zero_le_one.trans hF
  have hG0 := zero_le_one.trans hG
  have hL0 : 0 < L := by rw [hL]; exact mul_pos hU0 hV0
  have hL1 : 1 ≤ L := by
    rw [hL]
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  let KY := 1 + Real.log (2 * Y)
  let KL := 1 + Real.log (2 * L)
  have hKY : 0 ≤ KY := by dsimp [KY]; linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hKL : 0 ≤ KL := by dsimp [KL]; linarith [Real.log_nonneg (show 1 ≤ 2 * L by linarith)]
  have hQF : 0 ≤ 1 + Q / L := by positivity
  have hPF : 1 ≤ 1 + P / L := by linarith [div_nonneg hP0.le hL0.le]
  let R := KY ^ 2 * KL ^ 2 * d ^ 2 * D ^ 2 * U ^ 2 * V * P * (1 + Q / L) * B * F * G ^ 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hX : 2 * D ^ 2 * U * (Real.exp 4300000 * F * KL ^ 2 * L * A) ≤
      4 * Real.exp 4300000 * F * KL ^ 2 * D ^ 2 * U ^ 2 * V * P := by
    calc
      _ ≤ 2 * D ^ 2 * U * (Real.exp 4300000 * F * KL ^ 2 * L * (2 * P)) := by gcongr
      _ = _ := by rw [hL]; ring
  have hleft : averagedScalarBudget U L Q Y D d F A B G ^ 2 ≤
      ((2 * Real.exp 200) ^ 2 * 4 * Real.exp 4300000 * (Real.exp 301000 + 100000000)) * R := by
    unfold averagedScalarBudget
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤
      2 * D ^ 2 * U * (Real.exp 4300000 * F * (1 + Real.log (2 * L)) ^ 2 * L * A)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Real.exp 301000 + 100000000) * (1 + Q / L) * B)]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hX (sq_nonneg (2 * (Real.exp 200 * KY * d) * G)))
      (show 0 ≤ (Real.exp 301000 + 100000000) * (1 + Q / L) * B by positivity)
    convert hh using 1 <;> dsimp only [R, KY, KL] <;> ring
  apply (sq_le_sq₀ (by unfold averagedScalarBudget; positivity) (by positivity)).mp
  calc
    _ ≤ ((2 * Real.exp 200) ^ 2 * 4 * Real.exp 4300000 * (Real.exp 301000 + 100000000)) * R := hleft
    _ ≤ (Real.exp 3000000) ^ 2 * R := mul_le_mul_of_nonneg_right averaged_squared_constant_bound hR
    _ ≤ (Real.exp 3000000) ^ 2 * R * (1 + P / L) := le_mul_of_one_le_right (by positivity) hPF
    _ = _ := by
      simp only [mul_pow]
      rw [Real.sq_sqrt (mul_pos hV0 hP0).le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 + P / L) * (1 + Q / L)),
        Real.sq_sqrt hB, Real.sq_sqrt hF0]
      dsimp only [R, KY, KL]
      ring

lemma averaged_with_holomorphic_constant_bound :
    2 * Real.exp 3000000 + 1600 ≤ Real.exp 3100000 := by
  have h1600 : (1600 : ℝ) ≤ Real.exp 3000000 := by linarith [Real.add_one_le_exp (3000000 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp (100000 : ℝ)]
  have hh := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 3000000).le
  rw [← Real.exp_add] at hh
  norm_num at hh
  linarith

theorem averagedScalarBudget_with_holomorphic_bound {U V L P Q Y D d F A B G : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hL : L = U * V) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hY : 1 ≤ Y) (hD : 0 ≤ D) (hd : 0 ≤ d) (hF : 1 ≤ F)
    (hA : 0 ≤ A) (hAP : A ≤ 2 * P) (hB : 0 ≤ B) (hG : 1 ≤ G) :
    2 * averagedScalarBudget U L Q Y D d F A B G +
      1600 * d * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / L) * (1 + Q / L)) * Real.sqrt B ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * L)) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / L) * (1 + Q / L)) *
          Real.sqrt B * Real.sqrt F * G := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL0 : 0 < L := by rw [hL]; exact mul_pos hU0 hV0
  have hL1 : 1 ≤ L := by
    rw [hL]
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hKY : 1 ≤ 1 + Real.log (2 * Y) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hKL : 1 ≤ 1 + Real.log (2 * L) := by linarith [Real.log_nonneg (show 1 ≤ 2 * L by linarith)]
  have hFs : 1 ≤ Real.sqrt F := (Real.one_le_sqrt).mpr hF
  let T := d * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / L) * (1 + Q / L)) * Real.sqrt B
  let H := (1 + Real.log (2 * Y)) * (1 + Real.log (2 * L)) * Real.sqrt F * G
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 1 ≤ H := by
    dsimp [H]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hKY hKL) hFs) hG
  have hC : 0 ≤ H * T := mul_nonneg (zero_le_one.trans hH) hT
  have hb := averagedScalarBudget_bound hU hV hL hP hQ hY hD hd hF hA hAP hB hG
  have hb' : averagedScalarBudget U L Q Y D d F A B G ≤ Real.exp 3000000 * (H * T) := by
    convert hb using 1 <;> dsimp only [H, T] <;> ring
  have hh : 1600 * T ≤ 1600 * (H * T) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hT hH) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right averaged_with_holomorphic_constant_bound hC
  have htotal : 2 * averagedScalarBudget U L Q Y D d F A B G + 1600 * T ≤ Real.exp 3100000 * (H * T) := by
    nlinarith
  convert htotal using 1 <;> dsimp only [H, T] <;> ring

end Erdos287.DIAverage
