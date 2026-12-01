module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set

noncomputable section

/-- Cauchy--Schwarz on a finite real interval, in the squared form used for local `H¹` compactness. -/
lemma interval_integral_sq_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  by_cases he : a = b
  · subst b
    simp
  have hL : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab he)
  let L := b - a
  let D := ∫ t in a..b, g t
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t => g t ^ 2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hn : 0 ≤ ∫ t in a..b, (L * g t - D) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  have hcalc : (∫ t in a..b, (L * g t - D) ^ 2) =
      L ^ 2 * (∫ t in a..b, g t ^ 2) - L * D ^ 2 := by
    have hp (t : ℝ) : (L * g t - D) ^ 2 = L ^ 2 * g t ^ 2 - (2 * L * D) * g t + D ^ 2 := by ring
    simp_rw [hp]
    rw [intervalIntegral.integral_add (hi2.const_mul _ |>.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi2.const_mul _) (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    change L ^ 2 * (∫ t in a..b, g t ^ 2) - (2 * L * D) * D + L * D ^ 2 = _
    ring
  rw [hcalc] at hn
  change D ^ 2 ≤ L * ∫ t in a..b, g t ^ 2
  nlinarith

/-- The exact one-dimensional `H¹` square modulus of continuity. -/
theorem interval_H1_modulus {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  have hnorm : ‖f b - f a‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hab hf _ _
      (hf'.norm.intervalIntegrable_of_Icc hab)
    · intro t ht
      exact (hder t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · exact Filter.Eventually.of_forall (fun t ht => by
        rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv])
  have hn : 0 ≤ ∫ t in a..b, ‖f' t‖ :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (interval_integral_sq_le hab hf'.norm)

end

end Erdos287.SpectralGap
