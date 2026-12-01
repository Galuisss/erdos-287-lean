module

public import Erdos287.SpectralGap.IntervalH1

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set

noncomputable section

theorem interval_H1_modulus_of_range {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ^ 2 ≤ |x - y| * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this hy hx (le_of_not_ge hxy)
    simpa only [norm_sub_rev, abs_sub_comm] using hh
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hmod := interval_H1_modulus hxy (hf.mono hsub) (hf'.mono hsub)
    (fun t ht => hder t (hsub ht))
  have hmono : (∫ t in x..y, ‖f' t‖ ^ 2) ≤ ∫ t in a..b, ‖f' t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((hf'.norm.pow 2).intervalIntegrable_of_Icc hab)
  rw [norm_sub_rev]
  calc
    _ ≤ (y - x) * ∫ t in x..y, ‖f' t‖ ^ 2 := hmod
    _ ≤ (y - x) * ∫ t in a..b, ‖f' t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hxy)
    _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring

/-- Local `H¹` bounds give a uniform pointwise bound on a genuine complex interval function. -/
theorem interval_H1_value_bound {f f' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (b - a) * ‖f x‖ ^ 2 ≤ 2 * (∫ t in a..b, ‖f t‖ ^ 2) +
      2 * (b - a) ^ 2 * ∫ t in a..b, ‖f' t‖ ^ 2 := by
  let E := ∫ t in a..b, ‖f' t‖ ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖f x‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * (b - a) * E := by
    have hmod := interval_H1_modulus_of_range hab.le hf hf' hder hx ht
    have habs : |x - t| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
    have hmod' : ‖f x - f t‖ ^ 2 ≤ (b - a) * E :=
      hmod.trans (mul_le_mul_of_nonneg_right habs hE)
    have htriangle : ‖f x‖ ≤ ‖f t‖ + ‖f x - f t‖ := by
      simpa only [add_sub_cancel] using norm_add_le (f t) (f x - f t)
    nlinarith [norm_nonneg (f x), norm_nonneg (f t), norm_nonneg (f x - f t),
      sq_nonneg (‖f t‖ - ‖f x - f t‖)]
  have hi : IntervalIntegrable (fun t => 2 * ‖f t‖ ^ 2) volume a b :=
    ((hf.norm.pow 2).intervalIntegrable_of_Icc hab.le).const_mul 2
  have hInt := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hi.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hInt
  simp only [smul_eq_mul] at hInt
  dsimp only [E] at hInt
  nlinarith

end

end Erdos287.SpectralGap
