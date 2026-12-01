import Erdos287.KuznetsovRadial.SameSignNeumann

/-! The actual integer-order J kernel and its Lommel summation identity. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000

def nativeJNat (n : ℕ) (z : ℂ) : ℂ := Complex.besselJ (n : ℂ) z

def weightedJProduct (n : ℕ) (x y : ℂ) : ℂ :=
  (n : ℂ) * nativeJNat n x * nativeJNat n y

def lommelOrderWronskian (n : ℕ) (x y : ℂ) : ℂ :=
  nativeJNat (n + 1) x * nativeJNat n y - nativeJNat n x * nativeJNat (n + 1) y

lemma summable_norm_nativeJNat (z : ℂ) : Summable (fun n : ℕ => ‖nativeJNat n z‖) := by
  have hs := (Real.summable_pow_div_factorial (‖z‖ / 2)).mul_right (Real.exp (‖z‖ ^ 2 / 3))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_nativeJ_nat_argument n z) hs

lemma norm_weightedJProduct_le (n : ℕ) (x y : ℂ) :
    ‖weightedJProduct n x y‖ ≤
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3)) *
        (‖x‖ * ‖y‖ / 2) ^ n / (n.factorial : ℝ) := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hfact : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial by have hh := Nat.factorial_pos n; omega)
  have hy : ‖nativeJNat n y‖ ≤ (‖y‖ / 2) ^ n * Real.exp (‖y‖ ^ 2 / 3) := by
    apply (norm_nativeJ_nat_argument n y).trans
    gcongr
    exact div_le_self (by positivity) hfact
  rw [weightedJProduct, norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (2 : ℝ) ^ n *
        ((‖x‖ / 2) ^ n / (n.factorial : ℝ) * Real.exp (‖x‖ ^ 2 / 3)) *
        ((‖y‖ / 2) ^ n * Real.exp (‖y‖ ^ 2 / 3)) := by
      exact mul_le_mul (mul_le_mul hn (norm_nativeJ_nat_argument n x) (norm_nonneg _) (by positivity))
        hy (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show ‖x‖ * ‖y‖ / 2 = 2 * (‖x‖ / 2) * (‖y‖ / 2) by ring,
        mul_pow, mul_pow]
      ring

lemma summable_norm_weightedJProduct (x y : ℂ) :
    Summable (fun n : ℕ => ‖weightedJProduct n x y‖) := by
  have hs : Summable (fun n : ℕ =>
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3)) *
        (‖x‖ * ‖y‖ / 2) ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (‖x‖ * ‖y‖ / 2)).mul_left
      (Real.exp (‖x‖ ^ 2 / 3) * Real.exp (‖y‖ ^ 2 / 3))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_weightedJProduct_le n x y) hs

lemma weightedJProduct_lommel_step (n : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * weightedJProduct (n + 1) x y =
      x * y * (lommelOrderWronskian n x y - lommelOrderWronskian (n + 1) x y) := by
  have hrecx := nativeJ_order_recurrence (n : ℂ) x hx
  have hrecy := nativeJ_order_recurrence (n : ℂ) y hy
  unfold weightedJProduct lommelOrderWronskian nativeJNat
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
  simp only [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  rw [hrecx, hrecy]
  field_simp
  <;> ring

lemma weightedJProduct_sum_lommel (L : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * (∑ n ∈ Finset.range L, weightedJProduct (n + 1) x y) =
      x * y * (lommelOrderWronskian 0 x y - lommelOrderWronskian L x y) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, weightedJProduct_lommel_step L hx hy]
    ring

lemma tendsto_lommelOrderWronskian (x y : ℂ) :
    Tendsto (fun n : ℕ => lommelOrderWronskian n x y) atTop (𝓝 0) := by
  have hx := (summable_norm_nativeJNat x).of_norm.tendsto_atTop_zero
  have hy := (summable_norm_nativeJNat y).of_norm.tendsto_atTop_zero
  have hx' := hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hy' := hy.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [lommelOrderWronskian, Function.comp_apply, mul_zero, zero_mul, sub_zero] using
    (hx'.mul hy).sub (hx.mul hy')

/-- Lommel's actual all-integer-order product sum, proved from the native J recurrence. -/
theorem weightedJProduct_tsum_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * (x - y)) * (∑' n : ℕ, weightedJProduct n x y) =
      x * y * (nativeJNat 1 x * nativeJNat 0 y - nativeJNat 0 x * nativeJNat 1 y) := by
  have hs := (summable_norm_weightedJProduct x y).of_norm
  have he : (∑' n : ℕ, weightedJProduct n x y) = ∑' n : ℕ, weightedJProduct (n + 1) x y := by
    have hh := (hs.sum_add_tsum_nat_add 1).symm
    simpa only [Finset.sum_range_one, weightedJProduct, Nat.cast_zero, zero_mul, zero_add] using hh
  rw [he]
  have hh := ((hs.comp_injective Nat.succ_injective).hasSum.mul_left (2 * (x - y))).tendsto_sum_nat
  simp only [Function.comp_apply, Nat.succ_eq_add_one] at hh
  have hl := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => lommelOrderWronskian 0 x y)
    atTop (𝓝 (lommelOrderWronskian 0 x y))).sub (tendsto_lommelOrderWronskian x y)).const_mul (x * y)
  have heq : (fun L : ℕ => ∑ n ∈ Finset.range L,
      (2 * (x - y)) * weightedJProduct (n + 1) x y) =
      fun L : ℕ => x * y * (lommelOrderWronskian 0 x y - lommelOrderWronskian L x y) := by
    funext L
    rw [← Finset.mul_sum]
    exact weightedJProduct_sum_lommel L hx hy
  rw [heq] at hh
  have hlim := tendsto_nhds_unique hh hl
  simpa only [lommelOrderWronskian, zero_add, sub_zero] using hlim

end

end Erdos287.KuznetsovRadial
