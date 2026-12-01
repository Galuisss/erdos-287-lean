import Erdos287.BesselTransform.ExceptionalContinuity

/-! Genuine all-order contiguous identities for the native J kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 1400000

def regularized01Term (b w : ℂ) (n : ℕ) : ℂ :=
  w ^ n / ((n.factorial : ℂ) * Complex.Gamma (b + n))

lemma regularized01_eq_tsum (b w : ℂ) :
    Complex.regularizedHGFun 0 {b} w = ∑' n : ℕ, regularized01Term b w n := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {b} n (fun _ => w)) = _
  apply tsum_congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, regularized01Term]
  ring

lemma summable_regularized01Term (b w : ℂ) : Summable (regularized01Term b w) := by
  have hs : Summable (fun n : ℕ => Complex.regularizedHGFunSeries 0 {b} n (fun _ => w)) :=
    (Complex.regularizedHGFunSeries 0 {b}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  apply hs.congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, regularized01Term]
  ring

lemma regularized01Term_zero (b w : ℂ) : regularized01Term b w 0 = (Complex.Gamma b)⁻¹ := by
  simp only [regularized01Term, pow_zero, Nat.factorial_zero, Nat.cast_one, add_zero,
    Nat.cast_zero, one_mul, one_div]

lemma regularized01Term_contiguous (b w : ℂ) (n : ℕ) :
    regularized01Term b w (n + 1) = b * regularized01Term (b + 1) w (n + 1) +
      w * regularized01Term (b + 2) w n := by
  have hΓ := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + (n + 1 : ℕ))
  have h₁ : b + 1 + (n + 1 : ℕ) = b + (n + 1 : ℕ) + 1 := by ring
  have h₂ : b + 2 + (n : ℂ) = b + (n + 1 : ℕ) + 1 := by push_cast; ring
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [regularized01Term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_inv_rev, pow_succ] at hΓ ⊢
  simp only [Nat.cast_add, Nat.cast_one] at h₁ h₂
  rw [h₁, h₂, hΓ]
  have hc := mul_inv_cancel₀ hn
  linear_combination (w ^ n * w * (n.factorial : ℂ)⁻¹ *
    (Complex.Gamma (b + ((n : ℂ) + 1) + 1))⁻¹) * hc

/-- The native regularized 0F1 contiguous equation, including every Gamma zero. -/
theorem regularized01_contiguous (b w : ℂ) :
    Complex.regularizedHGFun 0 {b} w = b * Complex.regularizedHGFun 0 {b + 1} w +
      w * Complex.regularizedHGFun 0 {b + 2} w := by
  simp_rw [regularized01_eq_tsum]
  have hs := summable_regularized01Term b w
  have hs₁ := summable_regularized01Term (b + 1) w
  have hs₂ := summable_regularized01Term (b + 2) w
  have he (c : ℂ) : (∑' n : ℕ, regularized01Term c w n) = regularized01Term c w 0 +
      ∑' n : ℕ, regularized01Term c w (n + 1) := by
    simpa only [Finset.sum_range_one] using ((summable_regularized01Term c w).sum_add_tsum_nat_add 1).symm
  rw [he b, he (b + 1)]
  have hterms : (fun n : ℕ => regularized01Term b w (n + 1)) =
      fun n : ℕ => b * regularized01Term (b + 1) w (n + 1) + w * regularized01Term (b + 2) w n :=
    funext (regularized01Term_contiguous b w)
  rw [hterms]
  have hs₁shift : Summable (fun n : ℕ => regularized01Term (b + 1) w (n + 1)) :=
    hs₁.comp_injective Nat.succ_injective
  rw [(hs₁shift.mul_left b).tsum_add (hs₂.mul_left w),
    tsum_mul_left, tsum_mul_left, regularized01Term_zero, regularized01Term_zero,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b]
  ring

/-- The exact native J order recurrence, at every complex order and nonzero argument. -/
theorem nativeJ_order_recurrence (ν x : ℂ) (hx : x ≠ 0) :
    Complex.besselJ ν x = (2 * (ν + 1) / x) * Complex.besselJ (ν + 1) x -
      Complex.besselJ (ν + 2) x := by
  have hb : x / 2 ≠ 0 := div_ne_zero hx (by norm_num)
  have hp₁ : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by
    rw [Complex.cpow_add _ _ hb, Complex.cpow_one]
  have hp₂ : (x / 2) ^ (ν + 2) = (x / 2) ^ ν * (x / 2) ^ 2 := by
    rw [Complex.cpow_add _ _ hb, Complex.cpow_ofNat]
  simp only [Complex.besselJ]
  rw [regularized01_contiguous (ν + 1) (-(x / 2) ^ 2), hp₁, hp₂]
  have h₂ : ν + 1 + 2 = ν + 2 + 1 := by ring
  rw [h₂]
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
