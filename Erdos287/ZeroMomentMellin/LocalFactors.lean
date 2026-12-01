import Erdos287.ZeroMomentMellin.AbsoluteConvergence
import Erdos287.EulerFactors

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

/-- The three nonempty squarefree states for one prime in one coordinate. -/
def coordinatePrimeContribution (N : ℝ) (p : ℕ) (s s' : ℝ) : ℂ :=
  coordinateDirichletTerm N p 1 s s' + coordinateDirichletTerm N 1 p s s' +
    coordinateDirichletTerm N p p s s'

def primeDirichletFactor (k : ℕ) (N : ℝ) (p : ℕ) (s s' : Fin k → ℝ) : ℂ :=
  1 + ∑ i, coordinatePrimeContribution N p (s i) (s' i)

theorem coordinatePrimeContribution_eq {p : ℕ} (hp : p.Prime) (N s s' : ℝ) :
    coordinatePrimeContribution N p s s' =
      -((p : ℂ) ^ (-mellinShift N s) + (p : ℂ) ^ (-mellinShift N s') -
        (p : ℂ) ^ (-(mellinShift N s + mellinShift N s'))) / p := by
  have h1 : ∀ u : ℝ, mellinExponential (Real.log (1 : ℕ) / Real.log N) u = 1 := by
    intro u
    simp [mellinExponential]
  unfold coordinatePrimeContribution coordinateDirichletTerm
  simp only [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
    Int.cast_neg, Int.cast_one, Nat.lcm_one_right, Nat.lcm_one_left, Nat.lcm_self, h1,
    neg_mul, one_mul, mul_one]
  rw [mellinExponential_log_eq_cpow hp.pos N s,
    mellinExponential_log_eq_cpow hp.pos N s']
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [show -(mellinShift N s + mellinShift N s') =
    -mellinShift N s + -mellinShift N s' by ring, Complex.cpow_add _ _ hpC]
  ring

theorem primeDirichletFactor_eq {p : ℕ} (hp : p.Prime) (k : ℕ) (N : ℝ) (s s' : Fin k → ℝ) :
    primeDirichletFactor k N p s s' = EulerFactors.primeLocalFactor (p : ℝ) p
      (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i)) := by
  unfold primeDirichletFactor
  simp_rw [coordinatePrimeContribution_eq hp]
  unfold EulerFactors.primeLocalFactor EulerFactors.localFactor EulerFactors.primePower
  push_cast
  simp only [neg_div, Finset.sum_neg_distrib]
  rw [Finset.mul_sum]
  simp only [← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordinatePrimeContribution_norm_le {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 < N)
    (s s' : ℝ) :
    ‖coordinatePrimeContribution N p s s'‖ ≤ 3 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
  have hε : 0 < (Real.log N)⁻¹ := inv_pos.mpr (Real.log_pos hN)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hboth : pairMajorant (Real.log N)⁻¹ (p, p) ≤ (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
    rw [pairMajorant_eq hp.pos hp.pos]
    simp only [Nat.lcm_self]
    have hpε : (p : ℝ) ^ (-(Real.log N)⁻¹) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hpR (by linarith)
    calc
      _ ≤ (p : ℝ) ^ (-(Real.log N)⁻¹) / p :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hpε) (by positivity)
      _ = _ := by
        rw [show -1 - (Real.log N)⁻¹ = -(Real.log N)⁻¹ - 1 by ring,
          Real.rpow_sub (by exact_mod_cast hp.pos), Real.rpow_one]
  have hsingle : pairMajorant (Real.log N)⁻¹ (p, 1) = (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
    rw [pairMajorant_eq hp.pos (by decide)]
    simp only [Nat.cast_one, Real.one_rpow, mul_one, Nat.lcm_one_right]
    rw [show -1 - (Real.log N)⁻¹ = -(Real.log N)⁻¹ - 1 by ring,
      Real.rpow_sub (by exact_mod_cast hp.pos), Real.rpow_one]
  have hsingle' : pairMajorant (Real.log N)⁻¹ (1, p) = (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
    rw [pairMajorant_eq (by decide) hp.pos]
    simp only [Nat.cast_one, Real.one_rpow, one_mul, Nat.lcm_one_left]
    rw [show -1 - (Real.log N)⁻¹ = -(Real.log N)⁻¹ - 1 by ring,
      Real.rpow_sub (by exact_mod_cast hp.pos), Real.rpow_one]
  have ha := coordinateDirichletTerm_norm_le hN p 1 s s'
  have hb := coordinateDirichletTerm_norm_le hN 1 p s s'
  have hc := (coordinateDirichletTerm_norm_le hN p p s s').trans hboth
  rw [hsingle] at ha
  rw [hsingle'] at hb
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

theorem primeDirichletFactor_norm_sub_one_le {p : ℕ} (hp : p.Prime) (k : ℕ)
    {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    ‖primeDirichletFactor k N p s s' - 1‖ ≤
      3 * (k : ℝ) * (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
  simp only [primeDirichletFactor, add_sub_cancel_left]
  calc
    _ ≤ ∑ i, ‖coordinatePrimeContribution N p (s i) (s' i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, 3 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹) :=
      Finset.sum_le_sum fun i _ ↦ coordinatePrimeContribution_norm_le hp hN (s i) (s' i)
    _ = _ := by simp; ring

theorem primeDirichletFactor_multipliable (k : ℕ) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    Multipliable (fun p : Nat.Primes ↦ primeDirichletFactor k N p s s') := by
  have hsum : Summable (fun p : Nat.Primes ↦ ‖primeDirichletFactor k N p s s' - 1‖) := by
    apply ((Real.summable_nat_rpow.mpr (by have := inv_pos.mpr (Real.log_pos hN); linarith)
      : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - (Real.log N)⁻¹))).mul_left (3 * (k : ℝ))).comp_injective
        (Subtype.val_injective) |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    exact primeDirichletFactor_norm_sub_one_le p.property k hN s s'
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

end

end Erdos287.ZeroMomentMellin
