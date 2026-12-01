module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Concrete line sampling and finite-difference bounds from an integrable derivative. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter

lemma norm_sub_le_integral_derivative {f f' : ℝ → ℂ}
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ ≤ ∫ t in a..b, ‖f' t‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hf'.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_integral_norm hab

lemma norm_le_unitInterval_integral {f f' : ℝ → ℂ} (hf : Integrable f)
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) (a : ℝ) :
    ‖f a‖ ≤ ∫ t in a..a + 1, ‖f t‖ + ‖f' t‖ := by
  have hab : a ≤ a + 1 := by linarith
  have hp (s : ℝ) (hs : s ∈ Icc a (a + 1)) :
      ‖f a‖ ≤ ‖f s‖ + ∫ t in a..a + 1, ‖f' t‖ := by
    have hh : ‖f a‖ ≤ ‖f s‖ + ‖f s - f a‖ := by
      convert norm_sub_le (f s) (f s - f a) using 1 <;> abel
    apply hh.trans
    apply add_le_add le_rfl
    exact (norm_sub_le_integral_derivative hf' hd hs.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hf'.norm.intervalIntegrable)
  have hh := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hf.norm.intervalIntegrable.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hf.norm.intervalIntegrable
    intervalIntegrable_const, intervalIntegral.integral_const] at hh
  rw [intervalIntegral.integral_add hf.norm.intervalIntegrable hf'.norm.intervalIntegrable]
  simpa only [add_sub_cancel_left, smul_eq_mul, one_mul] using hh

/-- Every integer translate of a point can be sampled with one global `L¹ + derivative L¹` budget. -/
theorem sampling_norm_summable_and_tsum_le {f f' : ℝ → ℂ} (hf : Integrable f)
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) (a : ℝ) :
    Summable (fun k : ℤ => ‖f (a + k)‖) ∧
      (∑' k : ℤ, ‖f (a + k)‖) ≤ (∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖f' t‖ := by
  have hsum := ((hf.norm.add hf'.norm).hasSum_intervalIntegral a)
  simp only [Pi.add_apply] at hsum
  have hs : Summable (fun k : ℤ => ‖f (a + k)‖) :=
    hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_le_unitInterval_integral hf hf' hd (a + k))
  refine ⟨hs, ?_⟩
  have hh := hs.tsum_le_tsum (fun k : ℤ => norm_le_unitInterval_integral hf hf' hd (a + (k : ℝ)))
    hsum.summable
  rw [hsum.tsum_eq, integral_add hf.norm hf'.norm] at hh
  exact hh

theorem finite_variation_le_integral {f f' : ℝ → ℂ} (hf' : Integrable f')
    (hd : ∀ t, HasDerivAt f (f' t) t) {q : ℕ} (hq : 0 < q) (a : ℝ) :
    (∑ j ∈ Finset.range (q - 1), ‖f (a + (j + 1 : ℕ) / q) - f (a + (j : ℝ) / q)‖) ≤
      ∫ t in a..a + 1, ‖f' t‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ ∑ j ∈ Finset.range (q - 1),
        ∫ t in (a + (j : ℝ) / q)..(a + (j + 1 : ℕ) / q), ‖f' t‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply norm_sub_le_integral_derivative hf' hd
      have hcast : (j : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hcast hqR.le)
    _ = ∫ t in a..a + ((q - 1 : ℕ) : ℝ) / q, ‖f' t‖ := by
      have hh := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => a + (j : ℝ) / q) (n := q - 1)
        (fun j _ => hf'.norm.intervalIntegrable)
      simpa only [Nat.cast_zero, zero_div, add_zero] using hh
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl
        (by have := div_nonneg (Nat.cast_nonneg (q - 1)) hqR.le; linarith)
        (by have hh : ((q - 1 : ℕ) : ℝ) / q ≤ 1 := by
              rw [div_le_one hqR]
              exact_mod_cast Nat.sub_le q 1
            linarith)
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hf'.norm.intervalIntegrable

end

end Erdos287.HolomorphicPoincare
