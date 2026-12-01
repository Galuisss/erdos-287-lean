import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! Normalized Bessel coefficients and their derivatives in the order. -/

namespace Erdos287.BesselSeries

noncomputable section

open scoped BigOperators Topology

/-- The rising product `(1+z)⋯(n+z)`. -/
def orderProduct (z : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, ((k : ℂ) + 1 + z)

/-- The exact normalized hypergeometric term; take `w = ±x²/4`. -/
def term (w z : ℂ) (n : ℕ) : ℂ :=
  w ^ n / ((n.factorial : ℂ) * orderProduct z n)

/-- The logarithmic derivative of the rising product. -/
def orderSum (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((k : ℂ) + 1 + z)⁻¹

/-- The exact term derivative with respect to the order. -/
def termDeriv (w z : ℂ) (n : ℕ) : ℂ := -term w z n * orderSum z n

/-- The nonconstant part of the normalized Bessel series. -/
def remainder (w z : ℂ) : ℂ := ∑' n : ℕ, term w z (n + 1)

/-- The termwise derivative of the normalized remainder. -/
def remainderDeriv (w z : ℂ) : ℂ := ∑' n : ℕ, termDeriv w z (n + 1)

@[simp] lemma orderProduct_zero (z : ℂ) : orderProduct z 0 = 1 := by
  simp [orderProduct]

lemma orderProduct_succ (z : ℂ) (n : ℕ) :
    orderProduct z (n + 1) = orderProduct z n * ((n : ℂ) + 1 + z) := by
  simp [orderProduct, Finset.prod_range_succ]

@[simp] lemma term_zero (w z : ℂ) : term w z 0 = 1 := by simp [term]

lemma term_succ (w z : ℂ) (n : ℕ) :
    term w z (n + 1) = term w z n * (w / (n + 1) / ((n : ℂ) + 1 + z)) := by
  simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul, orderProduct_succ,
    Nat.cast_add, Nat.cast_one, div_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

@[simp] lemma orderSum_zero (z : ℂ) : orderSum z 0 = 0 := by simp [orderSum]

lemma orderSum_succ (z : ℂ) (n : ℕ) :
    orderSum z (n + 1) = orderSum z n + ((n : ℂ) + 1 + z)⁻¹ := by
  simp [orderSum, Finset.sum_range_succ]

/-- A lower bound for every denominator, uniform on a closed half-plane. -/
lemma half_le_norm_factor {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ‖(n : ℂ) + 1 + z‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma factor_ne_zero {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    (n : ℂ) + 1 + z ≠ 0 := by
  have h := half_le_norm_factor hz n
  intro he
  norm_num [he] at h

lemma orderProduct_ne_zero {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (n : ℕ) :
    orderProduct z n ≠ 0 := by
  unfold orderProduct
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ factor_ne_zero hz k

/-- Differentiation of the actual finite rational term. -/
lemma hasDerivAt_term {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    HasDerivAt (fun z ↦ term w z n) (termDeriv w z n) z := by
  induction n with
  | zero => simpa [termDeriv] using (hasDerivAt_const z (1 : ℂ))
  | succ n ih =>
    have hfac : HasDerivAt (fun z : ℂ ↦ (n : ℂ) + 1 + z) 1 z :=
      (hasDerivAt_id z).const_add _
    have hdiv := (hasDerivAt_const z (w / (n + 1))).div hfac (factor_ne_zero hz n)
    have hmul := ih.mul hdiv
    simp only [term_succ] at hmul ⊢
    convert hmul using 1
    dsimp [termDeriv]
    rw [term_succ, orderSum_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [factor_ne_zero hz n, hn]
    ring

end
end Erdos287.BesselSeries
