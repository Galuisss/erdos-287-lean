import Erdos287.ClassicalDI.KernelData.Coefficients.NumericalBudget
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter Erdos287.KernelIntegrals
open scoped Topology ContDiff

/-- The source's small-prime profile, with the same global smooth negative-axis extension. -/
def smallPrimeProfile (a t : ℝ) : ℝ := negativeCutoff a t * Integrals.chi (t / a - 1)

theorem smallPrimeProfile_contDiff (a : ℝ) : ContDiff ℝ ∞ (smallPrimeProfile a) :=
  (negativeCutoff_contDiff a).mul (Integrals.chi_contDiff.comp (by fun_prop))

theorem smallPrimeProfile_nonneg (a t : ℝ) : 0 ≤ smallPrimeProfile a t :=
  mul_nonneg (Integrals.chi_nonneg _) (Integrals.chi_nonneg _)

theorem smallPrimeProfile_le_one (a t : ℝ) : smallPrimeProfile a t ≤ 1 :=
  (mul_le_mul (Integrals.chi_le_one _) (Integrals.chi_le_one _) (Integrals.chi_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem smallPrimeProfile_eq_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a) :
    smallPrimeProfile a t = 1 := by
  rw [smallPrimeProfile, negativeCutoff_eq_one ha ht, one_mul]
  apply Integrals.chi_eq_one
  have hdiv : t / a ≤ 1 := (div_le_one ha).mpr hta
  linarith

theorem smallPrimeProfile_eq_zero_left {a t : ℝ} (ha : 0 < a) (ht : t ≤ -a / 2) :
    smallPrimeProfile a t = 0 := by simp [smallPrimeProfile, negativeCutoff_eq_zero ha ht]

theorem smallPrimeProfile_eq_zero_right {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) :
    smallPrimeProfile a t = 0 := by
  have hdiv : 2 ≤ t / a := (le_div_iff₀ ha).mpr (by linarith)
  have hz : Integrals.chi (t / a - 1) = 0 := Integrals.chi_eq_zero (by linarith)
  simp only [smallPrimeProfile, hz, mul_zero]

theorem smallPrimeProfile_hasCompactSupport {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (smallPrimeProfile a) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -a / 2) (b := 2 * a))
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  exact ht.elim (fun h ↦ smallPrimeProfile_eq_zero_left ha h.le)
    (fun h ↦ smallPrimeProfile_eq_zero_right ha h.le)

/-- The actual Möbius coefficient of the additional small-prime square. -/
def smallPrimeCoefficient (W y : ℕ) (a N : ℝ) (d : ℕ) : ℝ :=
  if d.Coprime W ∧ ∀ p ∈ d.primeFactors, p ≤ y then
    (ArithmeticFunction.moebius d : ℝ) * smallPrimeProfile a (Real.log d / Real.log N) else 0

theorem smallPrimeCoefficient_zero (W y : ℕ) (a N : ℝ) : smallPrimeCoefficient W y a N 0 = 0 := by
  simp [smallPrimeCoefficient]

theorem smallPrimeCoefficient_one (W y : ℕ) {a : ℝ} (ha : 0 < a) (N : ℝ) :
    smallPrimeCoefficient W y a N 1 = 1 := by
  simp [smallPrimeCoefficient, smallPrimeProfile_eq_one ha (t := 0) le_rfl ha.le]

theorem abs_smallPrimeCoefficient_le_one (W y : ℕ) (a N : ℝ) (d : ℕ) :
    |smallPrimeCoefficient W y a N d| ≤ 1 := by
  unfold smallPrimeCoefficient
  split_ifs
  · rw [abs_mul, abs_of_nonneg (smallPrimeProfile_nonneg _ _)]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    exact (mul_le_mul hmu (smallPrimeProfile_le_one _ _) (smallPrimeProfile_nonneg _ _) zero_le_one).trans_eq (one_mul _)
  · norm_num

theorem smallPrimeCoefficient_ne_zero_support (W y : ℕ) {a N : ℝ} (ha : 0 < a) (hN : 1 < N)
    {d : ℕ} (hd : smallPrimeCoefficient W y a N d ≠ 0) :
    0 < d ∧ (d : ℝ) ≤ N ^ (2 * a) ∧ d.Coprime W ∧ ∀ p ∈ d.primeFactors, p ≤ y := by
  have hd0 : d ≠ 0 := by intro h; subst d; exact hd (smallPrimeCoefficient_zero W y a N)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hcut : d.Coprime W ∧ ∀ p ∈ d.primeFactors, p ≤ y := by
    by_contra h
    exact hd (by simp only [smallPrimeCoefficient, ite_eq_right h])
  have hprof : smallPrimeProfile a (Real.log d / Real.log N) ≠ 0 := by
    intro h
    exact hd (by simp [smallPrimeCoefficient, h])
  have ht : Real.log d / Real.log N < 2 * a := lt_of_not_ge (fun h ↦ hprof (smallPrimeProfile_eq_zero_right ha h))
  have hnpos : 0 < N := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hlog : Real.log d ≤ Real.log (N ^ (2 * a)) := by
    rw [Real.log_rpow hnpos]
    exact ((div_lt_iff₀ (Real.log_pos hN)).mp ht).le
  exact ⟨hdpos, (Real.log_le_log_iff hdR (Real.rpow_pos_of_pos hnpos _)).mp hlog, hcut⟩

def smallPrimeCoefficients (W y : ℕ) (a N : ℝ) (ha : 0 < a) (hN : 1 < N) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range (⌊N ^ (2 * a)⌋₊ + 1)) (smallPrimeCoefficient W y a N)
    (fun _d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.le_floor (smallPrimeCoefficient_ne_zero_support W y ha hN hd).2.1)))

@[simp] theorem smallPrimeCoefficients_apply (W y : ℕ) (a N : ℝ) (ha : 0 < a) (hN : 1 < N) (d : ℕ) :
    smallPrimeCoefficients W y a N ha hN d = smallPrimeCoefficient W y a N d := rfl

theorem smallPrimeCoefficient_prime_gt {W y p : ℕ} (hp : p.Prime) (hyp : y < p) (a N : ℝ) :
    smallPrimeCoefficient W y a N p = 0 := by
  unfold smallPrimeCoefficient
  apply ite_eq_right
  intro h
  exact (not_le_of_gt hyp) (h.2 p (by simp [hp.primeFactors]))

def smallPrimeSquareWeight (W y : ℕ) (a N : ℝ) (r : ℕ) : ℝ :=
  (∑ d ∈ r.divisors, smallPrimeCoefficient W y a N d) ^ 2

theorem smallPrimeSquareWeight_nonneg (W y : ℕ) (a N : ℝ) (r : ℕ) :
    0 ≤ smallPrimeSquareWeight W y a N r := sq_nonneg _

theorem smallPrimeSquareWeight_prime {W y p : ℕ} (hp : p.Prime) (hyp : y < p)
    {a : ℝ} (ha : 0 < a) (N : ℝ) : smallPrimeSquareWeight W y a N p = 1 := by
  rw [smallPrimeSquareWeight, hp.divisors]
  rw [Finset.sum_pair (Ne.symm hp.ne_one), smallPrimeCoefficient_one W y ha N,
    smallPrimeCoefficient_prime_gt hp hyp]
  norm_num

end

end Erdos287.ClassicalDI.KernelData.Coefficients
