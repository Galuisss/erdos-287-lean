import Erdos287.RoughMoebius.EulerSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Explicit finite Euler-product estimates from the zeta integral-test bound. -/

noncomputable section

open Real Finset

namespace Erdos287.RoughMoebius

lemma prime_power_lt_one {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma primeFactor_pos {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    0 < (1 - (p : ℝ) ^ (-σ))⁻¹ := inv_pos.mpr (sub_pos.mpr (prime_power_lt_one hσ hp))

lemma primeFactor_one_le {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hden := sub_pos.mpr (prime_power_lt_one hσ hp)
  have h := one_div_le_one_div_of_le hden
    (sub_le_self (1 : ℝ) (Real.rpow_nonneg p.cast_nonneg (-σ)))
  simpa using h

lemma primeProduct_pos (P : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < primeProduct P σ := by
  apply prod_pos
  intro p hp
  exact primeFactor_pos hσ (mem_filter.mp hp).2

lemma primeProduct_one_le (P : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) : 1 ≤ primeProduct P σ := by
  unfold primeProduct
  exact one_le_prod₀ (fun p hp ↦ primeFactor_one_le hσ (mem_filter.mp hp).2)

lemma primeProduct_union_le (P Q : Finset ℕ) {σ : ℝ} (hσ : 0 < σ) :
    primeProduct (P ∪ Q) σ ≤ primeProduct P σ * primeProduct Q σ := by
  have heq : primeProduct (P ∪ Q) σ * primeProduct (P ∩ Q) σ =
      primeProduct P σ * primeProduct Q σ := by
    unfold primeProduct
    rw [filter_union, filter_inter_distrib, prod_union_inter]
  exact (le_mul_of_one_le_right (primeProduct_pos (P ∪ Q) hσ).le
    (primeProduct_one_le (P ∩ Q) hσ)).trans_eq heq

lemma log_primeProduct (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (primeProduct P σ) = ∑ p ∈ P, -Real.log (1 - (p : ℝ) ^ (-σ)) := by
  rw [primeProduct, filter_true_of_mem hP, Real.log_prod (fun p hp ↦ (primeFactor_pos hσ (hP p hp)).ne')]
  simp only [Real.log_inv]

lemma primeFactor_le_four {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hppos : (0 : ℝ) < p := by linarith
  have hz2 : ((p : ℝ) ^ (-σ)) ^ 2 ≤ (1 / 2 : ℝ) := by
    calc _ = (p : ℝ) ^ ((-σ) * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]; norm_num
         _ ≤ (p : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
         _ ≤ 1 / 2 := by
           rw [Real.rpow_neg_one]
           simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
  have hz : (p : ℝ) ^ (-σ) ≤ 3 / 4 := by nlinarith only [hz2, Real.rpow_pos_of_pos hppos (-σ)]
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (prime_power_lt_one (by linarith) hp))]
  linarith

lemma neg_log_one_sub_le_two_mul {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    -Real.log (1 - z) ≤ 2 * z := by
  have hd : 0 < 1 - z := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hl
  apply hl.trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hd]
  nlinarith only [mul_nonneg hz (show 0 ≤ 1 - 2 * z by linarith)]

lemma small_prime_rpow_le_exp {w : ℝ} (hw : 0 < Real.log w) {p : ℕ}
    (hp : 0 < p) (hpw : (p : ℝ) ≤ w) :
    (p : ℝ) ^ (1 / Real.log w) ≤ Real.exp 1 := by
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp
  have hlogp := Real.log_le_log hppos hpw
  rw [Real.rpow_def_of_pos hppos, Real.exp_le_exp]
  rw [mul_one_div, div_le_one hw]
  exact hlogp

/-- A fully explicit reciprocal-prime bound obtained from a finite Euler product and zeta. -/
theorem prime_reciprocal_sum_le {w : ℝ} (hw : 0 < Real.log w) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPw : ∀ p ∈ P, (p : ℝ) ≤ w) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.exp 1 * Real.log (1 + Real.log w) := by
  let α : ℝ := 1 / Real.log w
  have hα : 0 < α := by dsimp [α]; positivity
  have hθ : 0 < 1 + α := by linarith
  have hprod : primeProduct P (1 + α) ≤ 1 + Real.log w := by
    apply (primeProduct_le_zeta_bound P (by linarith : 1 < 1 + α)).trans_eq
    dsimp [α]
    field_simp
    ring
  have hpoint : ∀ p ∈ P, 1 / (p : ℝ) ≤ Real.exp 1 * (p : ℝ) ^ (-(1 + α)) := by
    intro p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hppow := small_prime_rpow_le_exp hw (hP p hp).pos (hPw p hp)
    have heq : (p : ℝ) ^ α * (p : ℝ) ^ (-(1 + α)) = (p : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hppos]
      congr 1
      ring
    calc _ = (p : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
         _ = (p : ℝ) ^ α * (p : ℝ) ^ (-(1 + α)) := heq.symm
         _ ≤ _ := mul_le_mul_of_nonneg_right hppow (Real.rpow_nonneg p.cast_nonneg _)
  have hlogpoint : ∀ p ∈ P, (p : ℝ) ^ (-(1 + α)) ≤ -Real.log (1 - (p : ℝ) ^ (-(1 + α))) := by
    intro p hp
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr (prime_power_lt_one hθ (hP p hp)))
    linarith
  have hlogsum : (∑ p ∈ P, (p : ℝ) ^ (-(1 + α))) ≤ Real.log (primeProduct P (1 + α)) := by
    rw [log_primeProduct P hP hθ]
    exact sum_le_sum hlogpoint
  have hlogprod : Real.log (primeProduct P (1 + α)) ≤ Real.log (1 + Real.log w) :=
    Real.log_le_log (primeProduct_pos P hθ) hprod
  calc
    _ ≤ ∑ p ∈ P, Real.exp 1 * (p : ℝ) ^ (-(1 + α)) := sum_le_sum hpoint
    _ = Real.exp 1 * ∑ p ∈ P, (p : ℝ) ^ (-(1 + α)) := (mul_sum ..).symm
    _ ≤ Real.exp 1 * Real.log (1 + Real.log w) :=
      mul_le_mul_of_nonneg_left (hlogsum.trans hlogprod) (Real.exp_pos _).le

end Erdos287.RoughMoebius
