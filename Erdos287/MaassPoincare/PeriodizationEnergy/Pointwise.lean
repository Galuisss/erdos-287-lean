module

public import Erdos287.MaassPoincare.PeriodizationEnergy.Gradient

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set

noncomputable section

def energy (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℝ := (dirichletDensity F F z).re

lemma energy_nonneg (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : 0 ≤ energy F z :=
  dirichletDensity_self_re_nonneg F z

lemma energy_eq (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    energy F z = z.im ^ 2 * (‖coordinateDerivative F z 1‖ ^ 2 + ‖coordinateDerivative F z Complex.I‖ ^ 2) := by
  rw [energy, dirichletDensity_self, Complex.ofReal_re]

lemma energy_term {N : ℕ} {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    energy (fun t => F (cuspRepresentative q • t)) z = energy F (cuspRepresentative q • z) :=
  congrArg Complex.re (dirichletDensity_term hF q z)

/-- The genuine intrinsic first-derivative periodization estimate, with exactly the original
primitive-row packing factor. Möbius rotations are retained by the actual Dirichlet covariance. -/
lemma energy_periodization_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    energy (PoincareBound.periodization N F) z ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∑' q : CuspCoset N, energy F (cuspRepresentative q • z) := by
  classical
  let hs := finite_height_ge hN z hb
  let s := hs.toFinset
  let L : CuspCoset N → ℂ →L[ℝ] ℂ := fun q => coordinateDerivative (fun t => F (cuspRepresentative q • t)) z
  have hzero (q : CuspCoset N) (hq : q ∉ s) : L q = 0 := by
    apply coordinateDerivative_term_eq_zero_of_height_lt hcut q z
    exact lt_of_not_ge (fun hh => hq (hs.mem_toFinset.mpr hh))
  have hgrad : coordinateDerivative (PoincareBound.periodization N F) z = ∑ q ∈ s, L q := by
    rw [coordinateDerivative_periodization hN hF hb hcut z]
    exact tsum_eq_sum hzero
  have hsum : (∑ q ∈ s, energy F (cuspRepresentative q • z)) =
      z.im ^ 2 * ∑ q ∈ s, (‖L q 1‖ ^ 2 + ‖L q Complex.I‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← energy_term hF q z, energy_eq]
  have htsum : (∑' q : CuspCoset N, energy F (cuspRepresentative q • z)) =
      ∑ q ∈ s, energy F (cuspRepresentative q • z) := by
    apply tsum_eq_sum
    intro q hq
    rw [← energy_term hF q z, energy_eq]
    change z.im ^ 2 * (‖L q 1‖ ^ 2 + ‖L q Complex.I‖ ^ 2) = 0
    rw [hzero q hq]
    simp
  have hcard : (s.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
    simpa only [s, ← Set.ncard_eq_toFinset_card _ hs] using ncard_height_ge_le hN z hb
  calc
    _ = z.im ^ 2 * (‖∑ q ∈ s, L q 1‖ ^ 2 + ‖∑ q ∈ s, L q Complex.I‖ ^ 2) := by
      rw [energy_eq, hgrad]
      simp only [sum_apply]
    _ ≤ z.im ^ 2 * ((s.card : ℝ) * (∑ q ∈ s, ‖L q 1‖ ^ 2) +
        (s.card : ℝ) * ∑ q ∈ s, ‖L q Complex.I‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_sq_le_card_sum_sq s (fun q => L q 1))
        (norm_sum_sq_le_card_sum_sq s (fun q => L q Complex.I))) (sq_nonneg _)
    _ = (s.card : ℝ) * ∑ q ∈ s, energy F (cuspRepresentative q • z) := by
      rw [hsum, Finset.sum_add_distrib]
      ring
    _ ≤ (1 + Real.pi / ((N : ℝ) * b)) * ∑ q ∈ s, energy F (cuspRepresentative q • z) :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => energy_nonneg F _))
    _ = _ := by rw [htsum]

end

end Erdos287.MaassPoincare.PeriodizationEnergy
