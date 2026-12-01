import Erdos287.RoughMoebius.Convolution
import Erdos287.RoughMoebius.EulerSeries
import Erdos287.RoughMoebius.QuotientBounds

/-! The actual square-root split and Rankin tail for rough Möbius sums. -/

noncomputable section

open Complex Real Finset

namespace Erdos287.RoughMoebius

variable {q : ℕ} [NeZero q] (P : Finset ℕ) (χ : DirichletCharacter ℂ q)

lemma small_term_bound (hχ : χ ≠ 1) {T : ℝ} {d : ℕ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hd : 0 < d) (hds : (d : ℝ) ≤ Real.sqrt T) :
    ‖smoothTwist P χ d * Perron.moebiusSum χ (T / d)‖ ≤
      (2000 * T ^ (1 - 1 / 200000 : ℝ)) * smoothWeight P 1 d := by
  by_cases hm : d ∈ Nat.factoredNumbers P
  · rw [smoothTwist, smoothIndicator_eq, ite_eq_left hm, Int.cast_one, mul_one,
      norm_mul, smoothWeight, ite_eq_left hm]
    have hM := moebius_quotient_bound χ hχ hT hq (by exact_mod_cast hd) hds
    have hn := mul_le_mul (χ.norm_le_one (d : ZMod q)) hM (norm_nonneg _) zero_le_one
    simpa [mul_assoc] using hn
  · simp [smoothTwist, smoothIndicator_eq, hm, smoothWeight]

lemma large_term_bound {T α : ℝ} {d : ℕ} (hT : 0 < T) (hα : 0 < α) (hd : 0 < d)
    (hds : Real.sqrt T ≤ (d : ℝ)) :
    ‖smoothTwist P χ d * Perron.moebiusSum χ (T / d)‖ ≤
      T ^ (1 - α / 2) * smoothWeight P (1 - α) d := by
  by_cases hm : d ∈ Nat.factoredNumbers P
  · rw [smoothTwist, smoothIndicator_eq, ite_eq_left hm, Int.cast_one, mul_one,
      norm_mul, smoothWeight, ite_eq_left hm]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hM : ‖Perron.moebiusSum χ (T / d)‖ ≤ T / d :=
      (Perron.norm_moebiusSum_le χ _).trans (Nat.floor_le (div_pos hT hdpos).le)
    apply (mul_le_mul (χ.norm_le_one (d : ZMod q)) hM (norm_nonneg _) zero_le_one).trans
    simpa using quotient_rankin_power hT hdpos hds hα
  · simp [smoothTwist, smoothIndicator_eq, hm, smoothWeight]

/-- Both finite divisor ranges are bounded by genuine smooth-number Euler products. -/
theorem roughSum_bound_products (hχ : χ ≠ 1) {T α : ℝ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hα : 0 < α) (hα1 : α < 1) :
    ‖roughSum P χ T‖ ≤
      (2000 * T ^ (1 - 1 / 200000 : ℝ)) * primeProduct P 1 +
      T ^ (1 - α / 2) * primeProduct P (1 - α) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  rw [roughSum_eq_convolution]
  apply (norm_sum_le _ _).trans
  have hpoint : ∀ d ∈ Icc 1 ⌊T⌋₊,
      ‖smoothTwist P χ d * Perron.moebiusSum χ (T / d)‖ ≤
        (2000 * T ^ (1 - 1 / 200000 : ℝ)) * smoothWeight P 1 d +
        T ^ (1 - α / 2) * smoothWeight P (1 - α) d := by
    intro d hd
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    by_cases hds : (d : ℝ) ≤ Real.sqrt T
    · apply (small_term_bound P χ hχ hT hq hdpos hds).trans
      exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hTpos.le _) (smoothWeight_nonneg P _ d))
    · apply (large_term_bound P χ hTpos hα hdpos (le_of_lt (lt_of_not_ge hds))).trans
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (smoothWeight_nonneg P _ d))
  apply (sum_le_sum hpoint).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finite_smoothWeight_le P (by norm_num : (0 : ℝ) < 1) _)
      (by positivity))
    (mul_le_mul_of_nonneg_left (finite_smoothWeight_le P (by linarith : 0 < 1 - α) _)
      (Real.rpow_nonneg hTpos.le _))

end Erdos287.RoughMoebius
