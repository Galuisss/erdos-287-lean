import Erdos287.BesselSeries.OrderAnalytic

/-! The source normalization agrees with mathlib's native Bessel function. -/

namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

lemma orderProduct_eq_pochhammer (z : ℂ) (n : ℕ) :
    orderProduct z n = (ascPochhammer ℂ n).eval (z + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orderProduct_succ, ascPochhammer_succ_eval, ih]
    congr 1
    ring

lemma gamma_orderProduct {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    Complex.Gamma (z + 1 + n) = Complex.Gamma (z + 1) * orderProduct z n := by
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (z + 1) (fun k he ↦ by
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  rw [← orderProduct_eq_pochhammer] at h
  exact (div_eq_iff hgamma).mp h |>.trans (mul_comm _ _)

lemma regularized_term_eq {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {z + 1} n * w ^ n =
      term w z n / Complex.Gamma (z + 1) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [gamma_orderProduct hz]
  simp only [term, div_eq_mul_inv, mul_inv_rev]
  ring

lemma regularized_eq_tsum {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Complex.regularizedHGFun 0 {z + 1} w =
      (∑' n : ℕ, term w z n) / Complex.Gamma (z + 1) := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  simp_rw [regularized_term_eq hz]
  exact tsum_div_const

/-- Absolute convergence for every complex argument on the denominator half-plane. -/
theorem summable_term_all {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Summable (term w z) := by
  have hs : Summable (fun n : ℕ ↦
      Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) :=
    (Complex.regularizedHGFunSeries 0 {z + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  apply (hs.mul_right (Complex.Gamma (z + 1))).congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularized_term_eq hz]
  exact div_mul_cancel₀ _ hgamma

theorem summable_norm_term_all {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    Summable (fun n : ℕ ↦ ‖term w z n‖) :=
  (summable_term_all hz w).norm

lemma tsum_term_eq_one_add_remainder {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    (∑' n : ℕ, term w z n) = 1 + remainder w z := by
  rw [← (summable_term_all hz w).sum_add_tsum_nat_add 1]
  simp [remainder]

/-- The usual modified Bessel function, with the actual regularized hypergeometric function. -/
def I (z x : ℂ) : ℂ :=
  (x / 2) ^ z * Complex.regularizedHGFun 0 {z + 1} ((x / 2) ^ 2)

/-- Native `J` has exactly the source's Gamma factor and normalized convergent remainder. -/
theorem besselJ_eq_prefactor_mul_remainder {z x : ℂ}
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Complex.besselJ z x =
      (x / 2) ^ z / Complex.Gamma (z + 1) * (1 + remainder (-(x / 2) ^ 2) z) := by
  rw [Complex.besselJ, regularized_eq_tsum hz, tsum_term_eq_one_add_remainder hz]
  ring

theorem I_eq_prefactor_mul_remainder {z x : ℂ}
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    I z x = (x / 2) ^ z / Complex.Gamma (z + 1) *
      (1 + remainder ((x / 2) ^ 2) z) := by
  rw [I, regularized_eq_tsum hz, tsum_term_eq_one_add_remainder hz]
  ring

end
end Erdos287.BesselSeries
