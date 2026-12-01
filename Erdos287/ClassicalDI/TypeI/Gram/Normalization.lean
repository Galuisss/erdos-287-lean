import Erdos287.ClassicalDI.TypeI.Gram.PowerSaving
import Erdos287.ClassicalDI.TypeI.Gram.KScaling
import Erdos287.ClassicalDI.TypeI.Monomials

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Payment CorrectedBound

set_option maxHeartbeats 600000

def outerGramFactor (Q D M d R C x : ℝ) : ℝ := Q ^ 2 * D * M ^ 2 / (d ^ 4 * R ^ 2 * C * x ^ 2)

def diagonalLengthTerm (Q D M d R C x H a : ℝ) : ℝ :=
  outerGramFactor Q D M d R C x * (C * D * R * H) * a ^ 2

def nonzeroLengthFourth (Q D M d R C x H a K : ℝ) : ℝ :=
  outerGramFactor Q D M d R C x ^ 2 * R ^ 2 * H ^ 2 * a ^ 4 * K

theorem diagonalLengthTerm_identity {Q D M d R C x H a : ℝ}
    (hd : d ≠ 0) (hR : R ≠ 0) (hC : C ≠ 0) (hx : x ≠ 0) :
    diagonalLengthTerm Q D M d R C x H a =
      (Q ^ 2 / (d ^ 4 * R)) * (a ^ 2 * H) * (D * M / x) ^ 2 := by
  unfold diagonalLengthTerm outerGramFactor
  field_simp <;> ring

theorem nonzeroLengthFourth_identity {Q D M d R C x H a K : ℝ}
    (hd : d ≠ 0) (hR : R ≠ 0) (hC : C ≠ 0) (hx : x ≠ 0) :
    nonzeroLengthFourth Q D M d R C x H a K =
      (Q ^ 4 * M ^ 2 / (d ^ 8 * R ^ 2 * C ^ 2 * x ^ 2)) *
        (a ^ 4 * H ^ 2) * (D * M / x) ^ 2 * K := by
  unfold nonzeroLengthFourth outerGramFactor
  field_simp <;> ring

theorem freeRatio_le {D M x L : ℝ} (hM : 0 < M) (hx : 0 < x) (hD : D ≤ L * x / M) :
    D * M / x ≤ L := by
  apply (div_le_iff₀ hx).mpr
  have hh := mul_le_mul_of_nonneg_right hD hM.le
  simpa only [div_mul_cancel₀ _ hM.ne'] using hh

theorem diagonalLengthTerm_bound {Q D M d R C x H a F L S : ℝ}
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hM : 0 < M) (hd : 1 ≤ d) (hR : 0 < R)
    (hC : 0 < C) (hx : 0 < x) (hF : 0 ≤ F) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (hDc : D ≤ L * x / M) (hFc : F ≤ L * Q) (hCc : C ≤ L * S)
    (hH : a ^ 2 * H ≤ F * d ^ 2 * R * C / M) :
    diagonalLengthTerm Q D M d R C x H a ≤ L ^ 4 * (Q ^ 3 * S / M) := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hratio := pow_le_pow_left₀ (div_nonneg (mul_nonneg hD hM.le) hx.le) (freeRatio_le hM hx hDc) 2
  rw [diagonalLengthTerm_identity hd0.ne' hR.ne' hC.ne' hx.ne']
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) hratio
    (sq_nonneg (D * M / x)) (show 0 ≤ Q ^ 2 / (d ^ 4 * R) * (F * d ^ 2 * R * C / M) by positivity)
  apply hh.trans
  have hFC := mul_le_mul hFc hCc hC.le (mul_nonneg hL0 hQ)
  have hd2 : 1 ≤ d ^ (2 : ℕ) := one_le_pow₀ hd
  calc
    _ = (L ^ 2 * Q ^ 2) * (F * C) / (d ^ 2 * M) := by field_simp <;> ring
    _ ≤ (L ^ 2 * Q ^ 2) * (F * C) / M :=
      div_le_div_of_nonneg_left (by positivity) hM (by nlinarith)
    _ ≤ (L ^ 2 * Q ^ 2) * ((L * Q) * (L * S)) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFC (by positivity)) hM.le
    _ = _ := by ring

theorem nonzeroLengthFourth_bound {Q D M d R C x H a F L K : ℝ}
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hM : 0 < M) (hd : 1 ≤ d) (hR : 0 < R)
    (hC : 0 < C) (hx : 0 < x) (ha : 0 ≤ a) (hF : 0 ≤ F) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hDc : D ≤ L * x / M) (hFc : F ≤ L * Q)
    (hH : a ^ 4 * H ^ 2 ≤ (F * d ^ 2 * R * C / M) ^ 2 * a) :
    nonzeroLengthFourth Q D M d R C x H a K ≤
      L ^ 4 * Q ^ 6 / x ^ 2 * (a * K) := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hratio := pow_le_pow_left₀ (div_nonneg (mul_nonneg hD hM.le) hx.le) (freeRatio_le hM hx hDc) 2
  rw [nonzeroLengthFourth_identity hd0.ne' hR.ne' hC.ne' hx.ne']
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) hratio (sq_nonneg _)
      (show 0 ≤ Q ^ 4 * M ^ 2 / (d ^ 8 * R ^ 2 * C ^ 2 * x ^ 2) *
        ((F * d ^ 2 * R * C / M) ^ 2 * a) by positivity)) hK
  apply hh.trans
  have hF2 := pow_le_pow_left₀ hF hFc 2
  have hd4 : 1 ≤ d ^ (4 : ℕ) := one_le_pow₀ hd
  calc
    _ = L ^ 2 * Q ^ 4 * F ^ 2 / (d ^ 4 * x ^ 2) * (a * K) := by field_simp <;> ring
    _ ≤ L ^ 2 * Q ^ 4 * F ^ 2 / x ^ 2 * (a * K) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg ha hK)
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hx) (by nlinarith [sq_pos_of_pos hx])
    _ ≤ L ^ 2 * Q ^ 4 * (L * Q) ^ 2 / x ^ 2 * (a * K) := by gcongr
    _ = _ := by ring

theorem weighted_shifted_four_terms {Q R S M x H a L : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hx : 0 < x)
    (hH : 0 ≤ H) (hHR : H ≤ Q * R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hL : 1 ≤ L)
    (hnatural : a * H ≤ L ^ (3 : ℕ) * (Q * R * S / M)) :
    a * (Q ^ 6 / x ^ 2 * correctedKSq Q (R ^ 2) (R * H) S (x / M)) ≤
      2 * L ^ 3 * Q ^ 3 * typeIFourthSum Q R S M x := by
  have hL0 : 0 < L := by linarith
  have hL3 : 1 ≤ L ^ (3 : ℕ) := one_le_pow₀ hL
  let b := a / L ^ (3 : ℕ)
  have hb0 : 0 ≤ b := div_nonneg ha0 (pow_nonneg hL0.le _)
  have hb1 : b ≤ 1 := (div_le_one (pow_pos hL0 3)).mpr (ha1.trans hL3)
  have hbH : b * H ≤ Q * R * S / M := by
    have he : b * H = (a * H) / L ^ (3 : ℕ) := by dsimp only [b]; ring
    rw [he]
    apply (div_le_iff₀ (pow_pos hL0 3)).mpr
    convert hnatural using 1 <;> ring
  have hh := typeI_KSq_four_terms_weighted hb0 hb1 hQ hR hS hM hx hH hHR hbH
  have hs := mul_le_mul_of_nonneg_left hh (show 0 ≤ L ^ 3 * Q ^ 3 by positivity)
  dsimp only [b] at hs
  convert hs using 1 <;> field_simp <;> ring

theorem nonzeroLengthFourth_four_terms {Q D M d R₀ C x H a F L R S K : ℝ}
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hM : 0 < M) (hd : 1 ≤ d) (hR₀ : 0 < R₀)
    (hC : 0 < C) (hx : 0 < x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hF : 0 ≤ F) (hL : 1 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hH : 0 ≤ H) (hHR : H ≤ Q * R)
    (hDc : D ≤ L * x / M) (hFc : F ≤ L * Q)
    (hheight : a ^ 4 * H ^ 2 ≤ (F * d ^ 2 * R₀ * C / M) ^ 2 * a)
    (hnatural : a * H ≤ L ^ (3 : ℕ) * (Q * R * S / M))
    (hKcap : K ≤ L ^ (6 : ℕ) * correctedKSq Q (R ^ 2) (R * H) S (x / M)) :
    nonzeroLengthFourth Q D M d R₀ C x H a K ≤
      2 * L ^ (13 : ℕ) * (Q ^ 3 * typeIFourthSum Q R S M x) := by
  have hb := nonzeroLengthFourth_bound hQ hD hM hd hR₀ hC hx ha0 hF hL hK hDc hFc hheight
  apply hb.trans
  have hk := mul_le_mul_of_nonneg_left hKcap ha0
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ L ^ 4 * Q ^ 6 / x ^ 2 by positivity)
  apply hh.trans
  have hp := mul_le_mul_of_nonneg_left
    (weighted_shifted_four_terms hQ hR hS hM hx hH hHR ha0 ha1 hL hnatural)
    (show 0 ≤ L ^ (10 : ℕ) by positivity)
  convert hp using 1 <;> ring

end

end Erdos287.ClassicalDI.TypeI.Gram
