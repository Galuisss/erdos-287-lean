import Erdos287.ClassicalDI.CorrectedBound.Family
import Erdos287.ClassicalDI.CorrectedBound.Product
import Erdos287.ClassicalDI.MellinBudget.IntervalColumn

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Finset Set MaassPoincare KuznetsovRadial SpectralProbe DIAverage DIBilinear
  PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

theorem coprimeDyadicPairs_card {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ((coprimeDyadicPairs U V).card : ℝ) ≤ 4 * U * V := by
  have hc : (coprimeDyadicPairs U V).card ≤ (dyadicPairWindow U V).card := by
    simpa only [coprimeDyadicPairs, card_univ, Fintype.card_coe] using
      (card_filter_le (univ : Finset (dyadicPairWindow U V))
        (fun q => q.val.1.Coprime q.val.2))
  exact (Nat.cast_le.mpr hc).trans (dyadicPairWindow_card hU hV)

theorem firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P Z I a hn0 q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * (IntervalMean.mean (U * V) Z I a hn0 +
        IntervalMean.mean (2 * (U * V)) Z I a hn0 +
          IntervalMean.mean (4 * (U * V)) Z I a hn0) := by
  have hregular :
      (∑ q : coprimeDyadicPairs U V,
        Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
          (∑ n ∈ I, ‖a n‖ ^ 2)) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by
    have hper (q : coprimeDyadicPairs U V) :
        Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
          (∑ n ∈ I, ‖a n‖ ^ 2) ≤
        Real.exp 301000 * (1 + P / (U * V)) * (2 * P) := by
      have hb := dyadicPairWindow_bounds hU.le hV.le q.val
      have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
      have hratio := div_le_div_of_nonneg_left hP.le (mul_pos hU hV) hlevel
      have hN0 : (0 : ℝ) < (q.val.val.1 * q.val.val.2 : ℕ) := by
        exact_mod_cast Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (Real.exp_pos _).le)
        hA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _q : coprimeDyadicPairs U V,
          Real.exp 301000 * (1 + P / (U * V)) * (2 * P) :=
        sum_le_sum fun q _ => hper q
      _ = ((coprimeDyadicPairs U V).card : ℝ) *
          (Real.exp 301000 * (1 + P / (U * V)) * (2 * P)) := by
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (4 * U * V) * (Real.exp 301000 * (1 + P / (U * V)) * (2 * P)) :=
        mul_le_mul_of_nonneg_right (coprimeDyadicPairs_card hU.le hV.le) (by positivity)
      _ = _ := by ring
  have hmass := product_surfaceMass_le hU hV hZ.le I a hn0 hF hdiv
  simpa only [firstFamilyEnergy, sum_add_distrib] using add_le_add hregular hmass

theorem phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        hn0 q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (IntervalMean.intervalSup (U * V) Z P hZ +
          IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
            IntervalMean.intervalSup (4 * (U * V)) Z P hZ) := by
  have hA :
      (∑ n ∈ I,
        ‖geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    simpa only [geometricMellinPhase_norm, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcard
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF I _ hn0 hA hdiv
  have h₁ := MellinBudget.source_firstColumn_mean_bound (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := MellinBudget.source_firstColumn_mean_bound (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := MellinBudget.source_firstColumn_mean_bound (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

theorem negative_phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (IntervalMean.intervalSup (U * V) Z P hZ +
          IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
            IntervalMean.intervalSup (4 * (U * V)) Z P hZ) := by
  have hcardNeg : ((I.image (fun n => -n)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (I.image (fun n => -n)).card ≤ I.card)).trans hcard
  have hA :
      (∑ n ∈ I.image (fun n => -n),
        ‖geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    simpa only [geometricMellinPhase_norm, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcardNeg
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF (I.image (fun n => -n)) _
    (SpectralProbe.Conjugation.negate_nonzero I hn0) hA hdiv
  have h₁ := MellinBudget.source_negative_firstColumn_mean_bound
    (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := MellinBudget.source_negative_firstColumn_mean_bound
    (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := MellinBudget.source_negative_firstColumn_mean_bound
    (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
