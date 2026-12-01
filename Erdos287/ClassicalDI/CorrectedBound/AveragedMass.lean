import Erdos287.ClassicalDI.CorrectedBound.AveragedEnergy

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset SpectralProbe PairPrimeMoment DIAverage

set_option backward.isDefEq.respectTransparency false

def firstMassBudget (U V P Z F : ℝ) (hZ : 0 < Z) : ℝ :=
  8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
    F * (IntervalMean.intervalSup (U * V) Z P hZ +
      IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
        IntervalMean.intervalSup (4 * (U * V)) Z P hZ)

theorem firstMassBudget_nonneg {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F) :
    0 ≤ firstMassBudget U V P Z F hZ := by
  exact add_nonneg (by positivity)
    (mul_nonneg hF (add_nonneg
      (add_nonneg (IntervalMean.intervalSup_nonneg _ _ _ hZ)
        (IntervalMean.intervalSup_nonneg _ _ _ hZ))
      (IntervalMean.intervalSup_nonneg _ _ _ hZ)))

theorem one_le_abelCost (ξ : ℂ) : 1 ≤ MellinBudget.abelCost ξ := by
  have hl : 0 ≤ |Real.pi * (ξ.re + ξ.im)| * Real.log 2 :=
    mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
  dsimp [MellinBudget.abelCost]
  nlinarith [sq_nonneg (|Real.pi * (ξ.re + ξ.im)| * Real.log 2)]

theorem phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  apply (phase_firstFamilyEnergy_sum_le hU hV hP hZ hF I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

theorem negative_phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  apply (negative_phase_firstFamilyEnergy_sum_le hU hV hP hZ hF
    I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

theorem sqrt_abel_mul_le (ξ : ℂ) {A : ℝ} (hA : 0 ≤ A) :
    Real.sqrt (MellinBudget.abelCost ξ * A) ≤
      MellinBudget.abelCost ξ * Real.sqrt A := by
  have ha := one_le_abelCost ξ
  rw [Real.sqrt_mul (MellinBudget.abelCost_nonneg ξ)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_self_iff.mpr (Or.inr ha)) (Real.sqrt_nonneg A)

end

end Erdos287.ClassicalDI.CorrectedBound
