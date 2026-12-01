import Erdos287.RootDistributionReduction.IntervalEnvelope

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

variable {q : ℕ} [NeZero q]

def productWindowCoefficient (q : ℕ) [NeZero q] (A B u : ℕ) (m : ZMod q) : ℂ :=
  intervalCoefficient q ((A / u + 1 : ℕ) : ℤ) (B / u - A / u) m

theorem productWindowCoefficient_le_envelope {A B u : ℕ} (hB : B < q) (m : ZMod q) :
    ‖productWindowCoefficient q A B u m‖ ≤ intervalFrequencyEnvelope q (-m) := by
  apply intervalCoefficient_le_envelope
  exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans hB.le)

/-- The literal product interval is a moving interval in the independent short variable. -/
theorem product_window_fourier {A B u v : ℕ} (hAB : A ≤ B) (hu : 0 < u) (hB : B < q) (hv : v < q) :
    (if A < u * v ∧ u * v ≤ B then (1 : ℂ) else 0) =
      ∑ m : ZMod q, productWindowCoefficient q A B u m * ZMod.stdAddChar (m * (v : ZMod q)) := by
  classical
  have hdiv : A / u ≤ B / u := Nat.div_le_div_right hAB
  have hlen : A / u + 1 + (B / u - A / u) = B / u + 1 := by omega
  have hmargin : A / u + 1 + (B / u - A / u) ≤ q := by
    rw [hlen]
    exact Nat.succ_le_of_lt ((Nat.div_le_self _ _).trans_lt hB)
  have hinterval := intervalCount_eq_ite (q := q) (A / u + 1) (B / u - A / u) hmargin (v : ZMod q)
  rw [ZMod.val_natCast_of_lt hv, hlen] at hinterval
  have hpred : (A / u + 1 ≤ v ∧ v < B / u + 1) ↔ A < u * v ∧ u * v ≤ B := by
    rw [Nat.add_one_le_iff, Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu]
    simp only [Nat.mul_comm]
  simp only [hpred] at hinterval
  rw [← hinterval, intervalCount_fourier]
  rfl

theorem moving_product_row_fourier (V : Finset ℕ) (β : ℕ → ℂ) (C : ℕ → ℕ → ℂ)
    {A B u : ℕ} (hAB : A ≤ B) (hu : 0 < u) (hB : B < q) (hV : ∀ v ∈ V, v < q) :
    (∑ v ∈ V, if A < u * v ∧ u * v ≤ B then β v * C u v else 0) =
      ∑ m : ZMod q, productWindowCoefficient q A B u m *
        ∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v := by
  classical
  calc
    _ = ∑ v ∈ V, (β v * C u v) *
        (∑ m : ZMod q, productWindowCoefficient q A B u m * ZMod.stdAddChar (m * (v : ZMod q))) := by
      apply sum_congr rfl
      intro v hv
      rw [← product_window_fourier hAB hu hB (hV v hv)]
      split_ifs <;> simp only [mul_one, mul_zero]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro v hv
      ring

/-- Every twisted short column is independent of the long variable. The moving
interval coefficients enter only through the fixed harmonic envelope. -/
theorem moving_product_row_sq_le (V : Finset ℕ) (β : ℕ → ℂ) (C : ℕ → ℕ → ℂ)
    {A B u : ℕ} (hAB : A ≤ B) (hu : 0 < u) (hB : B < q) (hV : ∀ v ∈ V, v < q) :
    ‖∑ v ∈ V, if A < u * v ∧ u * v ≤ B then β v * C u v else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v‖ ^ 2 := by
  rw [moving_product_row_fourier V β C hAB hu hB hV]
  apply (weighted_complex_sum_sq_le univ _ _ (fun m ↦ intervalFrequencyEnvelope q (-m))
    (fun m _ ↦ productWindowCoefficient_le_envelope hB m)).trans
  exact mul_le_mul_of_nonneg_right neg_intervalFrequencyEnvelope_l1
    (sum_nonneg (fun m hm ↦ mul_nonneg (intervalFrequencyEnvelope_nonneg _) (sq_nonneg _)))

theorem moving_product_rows_sq_le (U V : Finset ℕ) (w : ℕ → ℝ) (β : ℕ → ℂ) (C : ℕ → ℕ → ℂ)
    {A B : ℕ} (hAB : A ≤ B) (hB : B < q) (hU : ∀ u ∈ U, 0 < u) (hV : ∀ v ∈ V, v < q)
    (hw : ∀ u ∈ U, 0 ≤ w u) :
    (∑ u ∈ U, w u * ‖∑ v ∈ V, if A < u * v ∧ u * v ≤ B then β v * C u v else 0‖ ^ 2) ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ∑ u ∈ U, w u * ‖∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v‖ ^ 2 := by
  calc
    _ ≤ ∑ u ∈ U, w u * ((3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v‖ ^ 2) :=
      sum_le_sum (fun u hu ↦ mul_le_mul_of_nonneg_left (moving_product_row_sq_le V β C hAB (hU u hu) hB hV) (hw u hu))
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro u hu
      ring

theorem twisted_short_column_norm (β : ℕ → ℂ) (m : ZMod q) (v : ℕ) :
    ‖β v * ZMod.stdAddChar (m * (v : ZMod q))‖ = ‖β v‖ := by
  rw [norm_mul, Kloosterman.stdAddChar_norm, mul_one]

end

end Erdos287.PairPrimeMoment
