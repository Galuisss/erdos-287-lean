import Erdos287.HolomorphicPoincare.WeightTwoBound
import Erdos287.MaassPoincare.KloostermanBridge
import Erdos287.SinglePrimeMoment.TotientSeries

/-! Absolute all-modulus convergence of the actual weight-two Kloosterman–J-Bessel series. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma norm_kloostermanSum_le_seed (q : ℕ) [NeZero q] (m n : ℕ) (hn : 0 < n) :
    ‖kloostermanSum q m n‖ ≤ (q.divisors.card : ℝ) * Real.sqrt n * Real.sqrt q := by
  rw [kloostermanSum_eq_project, Kloosterman.sum_intCast]
  simp only [Int.cast_natCast]
  have hh := Kloosterman.completeKloosterman_weil_zmod q (m : ZMod q) (n : ℤ)
  simp only [Int.natAbs_natCast] at hh
  have hg : q.gcd ((m : ZMod q).val.gcd n) ≤ n :=
    Nat.le_of_dvd hn ((Nat.gcd_dvd_right q _).trans (Nat.gcd_dvd_right _ n))
  have hgR : (q.gcd ((m : ZMod q).val.gcd n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hg
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgR) (by positivity))
    (by positivity))

lemma norm_weightTwo_trace_term_le {N n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (q : Modulus N) :
    ‖kloostermanSum q.val m n * traceKernel 2 n m q.val‖ ≤
      (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n) *
        ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  rw [norm_mul]
  have hh := mul_le_mul (norm_kloostermanSum_le_seed q.val m n hn)
    (norm_traceKernel_two_le hn hm hq) (norm_nonneg _) (by positivity)
  apply hh.trans_eq
  have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n) *
        ((q.val.divisors.card : ℝ) * (Real.sqrt q.val / (q.val : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

/-- The endpoint weight-two arithmetic trace converges absolutely at every level and all positive
frequencies; Weil and the true divisor Dirichlet series supply the convergence. -/
theorem summable_weightTwo_bessel_trace {N n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Summable (fun q : Modulus N => kloostermanSum q.val m n * traceKernel 2 n m q.val) := by
  have hs := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left
        (Real.pi * Real.exp (2 * Real.pi) * m * Real.sqrt n)
  exact hs.of_norm_bounded (norm_weightTwo_trace_term_le hn hm)

/-- The actual convergent endpoint Fourier coefficients. -/
def weightTwoCoefficient (N n m : ℕ) : ℂ :=
  if m = 0 then 0 else (if m = n then 1 else 0) +
    ∑' q : Modulus N, kloostermanSum q.val m n * traceKernel 2 n m q.val

end

end Erdos287.HolomorphicPoincare
