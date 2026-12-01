import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Uniform first-order matching for the actual sieve Euler factors. -/

namespace Erdos287.EulerFactors

open scoped BigOperators

noncomputable section

lemma log_one_sub_remainder {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z) + z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le
    (show ‖-z‖ < 1 by rw [norm_neg]; linarith)
  simp only [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  apply h.trans
  rw [← div_eq_mul_inv, div_div]
  apply (div_le_iff₀ (by linarith : 0 < (1 - ‖z‖) * 2)).mpr
  nlinarith [sq_nonneg ‖z‖]

def coordinateModel (x : ℝ) (a b c : ℂ) : ℂ :=
  (1 - x * a) * (1 - x * b) / (1 - x * c)

def coordinateLog (x : ℝ) (a b c : ℂ) : ℂ :=
  Complex.log (1 - x * a) + Complex.log (1 - x * b) - Complex.log (1 - x * c)

def localFactor {k : ℕ} (y : ℝ) (a b c : Fin k → ℂ) : ℂ :=
  1 - y * ∑ i, (a i + b i - c i)

lemma coordinateLog_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖coordinateLog x a b c + x * (a + b - c)‖ ≤ 3 * x ^ 2 := by
  have hnorm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(x : ℂ) * z‖ ≤ x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_right hx hz
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖Complex.log (1 - x * z) + x * z‖ ≤ x ^ 2 :=
    (log_one_sub_remainder ((hnorm z hz).trans hx')).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) 2)
  have heq : coordinateLog x a b c + x * (a + b - c) =
      (Complex.log (1 - x * a) + x * a) +
      (Complex.log (1 - x * b) + x * b) -
      (Complex.log (1 - x * c) + x * c) := by unfold coordinateLog; ring
  rw [heq]
  calc
    _ ≤ ‖Complex.log (1 - x * a) + x * a‖ +
        ‖Complex.log (1 - x * b) + x * b‖ +
        ‖Complex.log (1 - x * c) + x * c‖ := (norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith [hbound a ha, hbound b hb, hbound c hc]

lemma sum_coordinate_norm {k : ℕ} {a b c : Fin k → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖∑ i, (a i + b i - c i)‖ ≤ 3 * k := by
  calc
    _ ≤ ∑ i, ‖a i + b i - c i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := (norm_sub_le (a i + b i) (c i)).trans
        (add_le_add (norm_add_le (a i) (b i)) le_rfl)
      linarith [ha i, hb i, hc i]
    _ = _ := by simp; ring

/-- The actual factor with denominator `p` or `p-1` matches the coordinate model to order `p⁻²`. -/
theorem local_log_remainder {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hy : 0 ≤ y)
    (hxy : x ≤ y) (hyx : y ≤ 2 * x) (hdelta : y - x ≤ 2 * x ^ 2)
    (hsmall : 3 * k * y ≤ 1 / 2) (a b c : Fin k → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖Complex.log (localFactor y a b c) - ∑ i, coordinateLog x (a i) (b i) (c i)‖ ≤
      50 * (k : ℝ) ^ 2 * x ^ 2 := by
  let S : ℂ := ∑ i, (a i + b i - c i)
  have hS : ‖S‖ ≤ 3 * k := sum_coordinate_norm ha hb hc
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnorm : ‖(y : ℂ) * S‖ ≤ 3 * k * y := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
    nlinarith [mul_le_mul_of_nonneg_left hS hy]
  have hactual : ‖Complex.log (localFactor y a b c) + y * S‖ ≤
      36 * (k : ℝ) ^ 2 * x ^ 2 := by
    apply (log_one_sub_remainder (hnorm.trans hsmall)).trans
    have hn : ‖(y : ℂ) * S‖ ≤ 6 * k * x := by
      have h := mul_le_mul_of_nonneg_left hyx (show 0 ≤ 3 * (k : ℝ) by positivity)
      nlinarith
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith
  have hmodel : ‖(∑ i, coordinateLog x (a i) (b i) (c i)) + x * S‖ ≤
      3 * k * x ^ 2 := by
    have heq : (∑ i, coordinateLog x (a i) (b i) (c i)) + x * S =
        ∑ i, (coordinateLog x (a i) (b i) (c i) + x * (a i + b i - c i)) := by
      simp only [S, Finset.mul_sum, Finset.sum_add_distrib]
    rw [heq]
    calc
      _ ≤ ∑ i, ‖coordinateLog x (a i) (b i) (c i) + x * (a i + b i - c i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, 3 * x ^ 2 := Finset.sum_le_sum fun i _ =>
        coordinateLog_remainder hx hx' (ha i) (hb i) (hc i)
      _ = _ := by simp; ring
  have hlinear : ‖((y : ℂ) - x) * S‖ ≤ 6 * k * x ^ 2 := by
    rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hxy)]
    have h := mul_le_mul hdelta hS (norm_nonneg _) (by positivity : 0 ≤ 2 * x ^ 2)
    nlinarith
  have heq : Complex.log (localFactor y a b c) -
      (∑ i, coordinateLog x (a i) (b i) (c i)) =
      (Complex.log (localFactor y a b c) + y * S) -
      ((∑ i, coordinateLog x (a i) (b i) (c i)) + x * S) - (y - x) * S := by
    ring
  rw [heq]
  have htriangle :
      ‖(Complex.log (localFactor y a b c) + y * S) -
        ((∑ i, coordinateLog x (a i) (b i) (c i)) + x * S) - (y - x) * S‖ ≤
      ‖Complex.log (localFactor y a b c) + y * S‖ +
        ‖(∑ i, coordinateLog x (a i) (b i) (c i)) + x * S‖ + ‖(y - x) * S‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  apply htriangle.trans
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hkpow (sq_nonneg x)]

lemma one_sub_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 - z ≠ 0 := by
  intro heq
  have hz1 : z = 1 := by linear_combination -heq
  rw [hz1, norm_one] at hz
  norm_num at hz

lemma exp_coordinateLog {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    Complex.exp (coordinateLog x a b c) = coordinateModel x a b c := by
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - (x : ℂ) * z ≠ 0 := by
    apply one_sub_ne_zero
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    exact (mul_le_of_le_one_right hx hz).trans hx'
  rw [coordinateLog, Complex.exp_sub, Complex.exp_add,
    Complex.exp_log (hn a ha), Complex.exp_log (hn b hb), Complex.exp_log (hn c hc)]
  rfl

lemma exp_local_log_difference {k : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hy : 0 ≤ y)
    (hsmall : 3 * k * y ≤ 1 / 2) (a b c : Fin k → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Complex.exp (Complex.log (localFactor y a b c) -
      ∑ i, coordinateLog x (a i) (b i) (c i)) =
        localFactor y a b c / ∏ i, coordinateModel x (a i) (b i) (c i) := by
  have hn : localFactor y a b c ≠ 0 := by
    apply one_sub_ne_zero
    have hS := sum_coordinate_norm ha hb hc
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left hS hy).trans (by nlinarith)
  rw [Complex.exp_sub, Complex.exp_log hn, Complex.exp_sum]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => exp_coordinateLog hx hx' (ha i) (hb i) (hc i))

private lemma reciprocal_denominator_budget {k : ℕ} (hk : 1 ≤ k) {p b : ℝ}
    (hp : 24 * k ≤ p) (hb : p - 1 ≤ b) (hb' : b ≤ p) :
    0 ≤ 1 / p ∧ 1 / p ≤ 1 / 2 ∧ 0 ≤ 1 / b ∧ 1 / p ≤ 1 / b ∧
      1 / b ≤ 2 * (1 / p) ∧ 1 / b - 1 / p ≤ 2 * (1 / p) ^ 2 ∧
      3 * k * (1 / b) ≤ 1 / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hx : 0 ≤ 1 / p := by positivity
  have hy : 0 ≤ 1 / b := by positivity
  have hyx : 1 / b ≤ 2 * (1 / p) := by
    rw [mul_one_div, div_le_div_iff₀ hb0 hp0]
    linarith
  have hdelta : 1 / b - 1 / p ≤ 2 * (1 / p) ^ 2 := by
    have heq : 1 / b - 1 / p = (1 / p) * (1 / b) * (p - b) := by
      field_simp
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (show p - b ≤ 1 by linarith)
      (mul_nonneg hx hy)
    have h2 := mul_le_mul_of_nonneg_left hyx hx
    nlinarith
  refine ⟨hx, (div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith),
    hy, one_div_le_one_div_of_le hb0 hb', hyx, hdelta, ?_⟩
  rw [mul_one_div, div_le_iff₀ hb0]
  linarith

def primePower (p : ℝ) (z : ℂ) : ℂ := (p : ℂ) ^ (-z)

lemma norm_primePower_le {p : ℝ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖primePower p z‖ ≤ 1 := by
  rw [primePower, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < p), Complex.neg_re]
  simpa using Real.rpow_le_rpow_of_exponent_le hp (show -z.re ≤ 0 by linarith)

/-- The actual prime-local logarithmic comparison, for either sieve denominator. -/
theorem prime_local_log_remainder {k : ℕ} (hk : 1 ≤ k) {p b : ℝ}
    (hp : 24 * k ≤ p) (hb : p - 1 ≤ b) (hb' : b ≤ p) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖Complex.log (localFactor (1 / b) (fun i => primePower p (z i))
        (fun i => primePower p (z' i)) (fun i => primePower p (z i + z' i))) -
      ∑ i, coordinateLog (1 / p) (primePower p (z i)) (primePower p (z' i))
        (primePower p (z i + z' i))‖ ≤ 50 * (k : ℝ) ^ 2 / p ^ 2 := by
  obtain ⟨hx, hx', hy, hxy, hyx, hdelta, hsmall⟩ := reciprocal_denominator_budget hk hp hb hb'
  have hp1 : 1 ≤ p := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := local_log_remainder hk hx hx' hy hxy hyx hdelta hsmall
    (fun i => primePower p (z i)) (fun i => primePower p (z' i))
    (fun i => primePower p (z i + z' i))
    (fun i => norm_primePower_le hp1 (hz i))
    (fun i => norm_primePower_le hp1 (hz' i))
    (fun i => norm_primePower_le hp1 (by simpa only [Complex.add_re] using add_nonneg (hz i) (hz' i)))
  simpa only [div_pow, one_pow, mul_one_div] using h

theorem prime_local_ratio_remainder {k : ℕ} (hk : 1 ≤ k) {p b : ℝ}
    (hp : 24 * k ≤ p) (hb : p - 1 ≤ b) (hb' : b ≤ p) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖localFactor (1 / b) (fun i => primePower p (z i))
        (fun i => primePower p (z' i)) (fun i => primePower p (z i + z' i)) /
      (∏ i, coordinateModel (1 / p) (primePower p (z i)) (primePower p (z' i))
        (primePower p (z i + z' i))) - 1‖ ≤ 100 * (k : ℝ) ^ 2 / p ^ 2 := by
  have hlog := prime_local_log_remainder hk hp hb hb' z z' hz hz'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hbudget : 50 * (k : ℝ) ^ 2 / p ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp0)).mpr
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 24 * (k : ℝ)) hp 2
    nlinarith [sq_nonneg (k : ℝ)]
  obtain ⟨hx, hx', hy, _, _, _, hsmall⟩ := reciprocal_denominator_budget hk hp hb hb'
  rw [← exp_local_log_difference hx hx' hy hsmall _ _ _
    (fun i => norm_primePower_le hp1 (hz i))
    (fun i => norm_primePower_le hp1 (hz' i))
    (fun i => norm_primePower_le hp1 (by simpa only [Complex.add_re] using add_nonneg (hz i) (hz' i)))]
  apply (Complex.norm_exp_sub_one_le (hlog.trans hbudget)).trans
  calc
    _ ≤ 2 * (50 * (k : ℝ) ^ 2 / p ^ 2) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = _ := by ring

def primeLocalFactor {k : ℕ} (p b : ℝ) (z z' : Fin k → ℂ) : ℂ :=
  localFactor (1 / b) (fun i => primePower p (z i)) (fun i => primePower p (z' i))
    (fun i => primePower p (z i + z' i))

def primeModel {k : ℕ} (p : ℝ) (z z' : Fin k → ℂ) : ℂ :=
  ∏ i, coordinateModel (1 / p) (primePower p (z i)) (primePower p (z' i))
    (primePower p (z i + z' i))

def primeLogError {k : ℕ} (p b : ℝ) (z z' : Fin k → ℂ) : ℂ :=
  Complex.log (primeLocalFactor p b z z') -
    ∑ i, coordinateLog (1 / p) (primePower p (z i)) (primePower p (z' i))
      (primePower p (z i + z' i))

/-- Finite Euler products keep the total second-order prime error. -/
theorem prime_product_relative_error {k : ℕ} (hk : 1 ≤ k) (P : Finset ℕ)
    (b : ℕ → ℝ) (hp : ∀ p ∈ P, 24 * (k : ℝ) ≤ p)
    (hb : ∀ p ∈ P, (p : ℝ) - 1 ≤ b p) (hb' : ∀ p ∈ P, b p ≤ p)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re)
    (hbudget : 50 * (k : ℝ) ^ 2 * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1) :
    ‖(∏ p ∈ P, primeLocalFactor p (b p) z z') / (∏ p ∈ P, primeModel p z z') - 1‖ ≤
      100 * (k : ℝ) ^ 2 * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
  have hsum : ‖∑ p ∈ P, primeLogError p (b p) z z'‖ ≤
      50 * (k : ℝ) ^ 2 * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ p ∈ P, ‖primeLogError p (b p) z z'‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P, 50 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum fun p hpP => prime_local_log_remainder hk
          (hp p hpP) (hb p hpP) (hb' p hpP) z z' hz hz'
      _ = _ := by simp only [Finset.mul_sum, mul_one_div]
  have hexp : Complex.exp (∑ p ∈ P, primeLogError p (b p) z z') =
      (∏ p ∈ P, primeLocalFactor p (b p) z z') / (∏ p ∈ P, primeModel p z z') := by
    rw [Complex.exp_sum, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hpP
    obtain ⟨hx, hx', hy, _, _, _, hsmall⟩ :=
      reciprocal_denominator_budget hk (hp p hpP) (hb p hpP) (hb' p hpP)
    have hp1 : (1 : ℝ) ≤ p := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpp := hp p hpP
      linarith
    exact exp_local_log_difference hx hx' hy hsmall _ _ _
      (fun i => norm_primePower_le hp1 (hz i))
      (fun i => norm_primePower_le hp1 (hz' i))
      (fun i => norm_primePower_le hp1 (by simpa only [Complex.add_re] using add_nonneg (hz i) (hz' i)))
  rw [← hexp]
  apply (Complex.norm_exp_sub_one_le (hsum.trans hbudget)).trans
  calc
    _ ≤ 2 * (50 * (k : ℝ) ^ 2 * (∑ p ∈ P, 1 / (p : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

lemma sum_large_reciprocal_squares (U : ℕ) (hU : 0 < U) (P : Finset ℕ)
    (hP : ∀ p ∈ P, U < p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (U : ℝ) := by
  let R := max U (P.sup id)
  have hsub : P ⊆ Finset.Ioc U R := by
    intro p hp
    exact Finset.mem_Ioc.mpr ⟨hP p hp, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ p ∈ Finset.Ioc U R, ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (U : ℝ)⁻¹ - (R : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hU.ne' (le_max_left _ _)
    _ ≤ _ := by
      rw [one_div]
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg R))

theorem large_factor_product_relative_error {k U : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ) (hP : ∀ p ∈ P, U < p)
    (b : ℕ → ℝ) (hb : ∀ p ∈ P, (p : ℝ) - 1 ≤ b p) (hb' : ∀ p ∈ P, b p ≤ p)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) :
    ‖(∏ p ∈ P, primeLocalFactor p (b p) z z') / (∏ p ∈ P, primeModel p z z') - 1‖ ≤
      100 * (k : ℝ) ^ 2 / U := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hUpos : 0 < U := by nlinarith
  have hUpos' : (0 : ℝ) < U := by exact_mod_cast hUpos
  have hU' : 100 * (k : ℝ) ^ 2 ≤ U := by exact_mod_cast hU
  have hsum := sum_large_reciprocal_squares U hUpos P hP
  have hbudget : 50 * (k : ℝ) ^ 2 * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
    calc
      _ ≤ 50 * (k : ℝ) ^ 2 * (1 / (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 50 * (k : ℝ) ^ 2 / U := by ring
      _ ≤ 1 := (div_le_iff₀ hUpos').mpr (by nlinarith [sq_nonneg (k : ℝ)])
  apply (prime_product_relative_error hk P b (fun p hp => ?_) hb hb' z z' hz hz' hbudget).trans
  · have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 100 * (k : ℝ) ^ 2 by positivity)
    simpa only [mul_one_div] using h
  · have h := hP p hp
    exact_mod_cast (show 24 * k ≤ p by nlinarith)

end

end Erdos287.EulerFactors
