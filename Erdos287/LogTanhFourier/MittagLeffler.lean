import Erdos287.LogTanhFourier.Expansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def oddResolvent (a : ℝ) (n : ℕ) : ℝ := 1 / ((2 * (n : ℝ) + 1) ^ 2 + a ^ 2)

lemma summable_oddResolvent (a : ℝ) : Summable (oddResolvent a) := by
  have hs : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Function.Injective (fun n : ℕ => 2 * n + 1) by intro n m h; dsimp only at h; omega)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
  refine hs.of_nonneg_of_le (fun n => by unfold oddResolvent; positivity) ?_
  intro n
  unfold oddResolvent
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith [sq_nonneg a]

lemma tsum_oddResolvent_zero : (∑' n : ℕ, oddResolvent 0 n) = Real.pi ^ 2 / 8 := by
  have heven : HasSum (fun n : ℕ => 1 / ((2 * n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    convert hasSum_zeta_two.mul_left (1 / 4 : ℝ) using 1
    · ext n
      push_cast
      rw [mul_pow, one_div_mul_one_div]
      norm_num
    · ring
  have ho : Summable (fun n : ℕ => 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
    convert summable_oddResolvent 0 using 1
    ext n
    simp [oddResolvent]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) heven.summable ho
  rw [heven.tsum_eq, hasSum_zeta_two.tsum_eq] at hsplit
  have heq : (∑' n : ℕ, oddResolvent 0 n) = ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    congr 1
    ext n
    simp [oddResolvent]
  rw [heq]
  linarith

lemma cot_half_add_imag (a : ℝ) :
    Complex.cot ((Real.pi : ℂ) * ((1 + (a : ℂ) * Complex.I) / 2)) =
      -(Real.tanh (Real.pi * a / 2) : ℂ) * Complex.I := by
  rw [show (Real.pi : ℂ) * ((1 + (a : ℂ) * Complex.I) / 2) =
      ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
    Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_tanh,
    Complex.tanh_eq_sinh_div_cosh]
  ring

lemma inv_half_add_imag_im (b a : ℝ) (hb : b ≠ 0) :
    (1 / (((b : ℂ) + (a : ℂ) * Complex.I) / 2)).im = -2 * a / (b ^ 2 + a ^ 2) := by
  have hd : b ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp [Complex.div_im, Complex.div_re, Complex.normSq_apply]
  field_simp [hd]
  <;> ring

lemma oddResolvent_cot_term_im (a : ℝ) (n : ℕ) :
    (cotTerm ((1 + (a : ℂ) * Complex.I) / 2) n).im =
      -2 * a * (oddResolvent a n + oddResolvent a (n + 1)) := by
  have hminus : (1 + (a : ℂ) * Complex.I) / 2 - (n + 1) =
      (((-(2 * (n : ℝ) + 1) : ℝ) : ℂ) + (a : ℂ) * Complex.I) / 2 := by
    push_cast
    ring
  have hplus : (1 + (a : ℂ) * Complex.I) / 2 + (n + 1) =
      (((2 * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) + (a : ℂ) * Complex.I) / 2 := by
    push_cast
    ring
  rw [cotTerm, Complex.add_im, hminus, hplus,
    inv_half_add_imag_im _ _ (neg_ne_zero.mpr (by positivity)),
    inv_half_add_imag_im _ _ (by positivity)]
  unfold oddResolvent
  rw [neg_sq]
  ring

lemma oddResolvent_inv_im (a : ℝ) :
    (1 / ((1 + (a : ℂ) * Complex.I) / 2)).im = -2 * a * oddResolvent a 0 := by
  simpa [oddResolvent, div_eq_mul_inv] using inv_half_add_imag_im 1 a one_ne_zero

lemma tsum_oddResolvent {a : ℝ} (ha : a ≠ 0) :
    (∑' n : ℕ, oddResolvent a n) = Real.pi * Real.tanh (Real.pi * a / 2) / (4 * a) := by
  let z : ℂ := (1 + (a : ℂ) * Complex.I) / 2
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hi := congrArg Complex.im hn
    simp [z] at hi
    exact ha (by linarith)
  have hc := congrArg Complex.im (cot_series_rep' hz)
  rw [Complex.sub_im, Complex.im_tsum (summable_cotTerm hz)] at hc
  have hcval : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)).im =
      -Real.pi * Real.tanh (Real.pi * a / 2) := by
    rw [show z = (1 + (a : ℂ) * Complex.I) / 2 from rfl, cot_half_add_imag]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]
    ring
  rw [hcval] at hc
  have hs := summable_oddResolvent a
  have hsucc : Summable (fun n : ℕ => oddResolvent a (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  change -Real.pi * Real.tanh (Real.pi * a / 2) -
    (1 / ((1 + (a : ℂ) * Complex.I) / 2)).im =
    ∑' n : ℕ, (cotTerm ((1 + (a : ℂ) * Complex.I) / 2) n).im at hc
  simp_rw [oddResolvent_cot_term_im, oddResolvent_inv_im] at hc
  rw [tsum_mul_left, hs.tsum_add hsucc] at hc
  have hsplit := hs.tsum_eq_zero_add
  apply (eq_div_iff (mul_ne_zero (by norm_num) ha)).mpr
  linear_combination hc + 2 * a * hsplit

end
end Erdos287.KuznetsovRadial
