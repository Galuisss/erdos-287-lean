import Erdos287.KuznetsovRadial.SameSignLommel

/-! The true odd-order Neumann projection kernel, with its finite J₀/J₁ formula. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1800000

def neumannKernel (x y : ℂ) : ℂ :=
  ∑' k : ℕ, 2 * weightedJProduct (2 * k + 1) x y

lemma nativeJNat_neg (n : ℕ) (z : ℂ) :
    nativeJNat n (-z) = (-1 : ℂ) ^ n * nativeJNat n z := by
  simpa only [nativeJNat, Int.cast_natCast, zpow_natCast] using
    Complex.besselJ_int_neg (n : ℤ) z

lemma weightedJProduct_neg (n : ℕ) (x y : ℂ) :
    weightedJProduct n x (-y) = (-1 : ℂ) ^ n * weightedJProduct n x y := by
  rw [weightedJProduct, nativeJNat_neg, weightedJProduct]
  ring

lemma summable_norm_neumannKernel (x y : ℂ) :
    Summable (fun k : ℕ => ‖2 * weightedJProduct (2 * k + 1) x y‖) := by
  have hs := ((summable_norm_weightedJProduct x y).comp_injective
    (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)).mul_left 2
  simpa only [norm_mul, Function.comp_apply, show ‖(2 : ℂ)‖ = 2 by norm_num] using hs

lemma neumannKernel_eq_difference (x y : ℂ) :
    neumannKernel x y = (∑' n : ℕ, weightedJProduct n x y) -
      ∑' n : ℕ, weightedJProduct n x (-y) := by
  let f : ℕ → ℂ := fun n => weightedJProduct n x y - weightedJProduct n x (-y)
  have ha := (summable_norm_weightedJProduct x y).of_norm
  have hb := (summable_norm_weightedJProduct x (-y)).of_norm
  have hs : Summable f := ha.sub hb
  have he (k : ℕ) : f (2 * k) = 0 := by
    simp only [f, weightedJProduct_neg, pow_mul, neg_one_sq, one_pow, one_mul, sub_self]
  have ho (k : ℕ) : f (2 * k + 1) = 2 * weightedJProduct (2 * k + 1) x y := by
    simp only [f, weightedJProduct_neg, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul, neg_one_mul, sub_neg_eq_add]
    ring
  have hsplit := tsum_even_add_odd
    (hs.comp_injective (by intro a b h; change 2 * a = 2 * b at h; omega))
    (hs.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  simp only [he, ho, tsum_zero, zero_add] at hsplit
  exact hsplit.trans (ha.tsum_sub hb)

/-- The finite native-J formula for the actual odd-order Neumann kernel. -/
theorem neumannKernel_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ 2 - y ^ 2) * neumannKernel x y =
      x * y * (x * nativeJNat 1 x * nativeJNat 0 y - y * nativeJNat 0 x * nativeJNat 1 y) := by
  have hp := weightedJProduct_tsum_lommel hx hy
  have hm := weightedJProduct_tsum_lommel hx (neg_ne_zero.mpr hy)
  simp only [nativeJNat_neg, pow_zero, pow_one, one_mul, neg_one_mul] at hm
  rw [neumannKernel_eq_difference]
  linear_combination ((x + y) / 2) * hp - ((x - y) / 2) * hm

theorem neumannKernel_eq_lommel {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ^ 2 ≠ y ^ 2) :
    neumannKernel x y =
      x * y * (x * nativeJNat 1 x * nativeJNat 0 y - y * nativeJNat 0 x * nativeJNat 1 y) /
        (x ^ 2 - y ^ 2) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
  simpa only [mul_comm] using neumannKernel_lommel hx hy

end

end Erdos287.KuznetsovRadial
