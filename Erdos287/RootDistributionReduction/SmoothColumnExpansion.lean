import Erdos287.RootDistributionReduction.CanonicalSmoothRows
import Erdos287.RootDistributionReduction.TypeIIDispersion

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions

def smoothedCRTColumnPair {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short v₁ v₂ : ℕ) (M : ℝ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
    (rootCRTColumn A U e lam f T short u v₁ * star (rootCRTColumn A U e lam f T short u v₂))

theorem smoothedCRTColumnPair_eq_labels {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short v₁ v₂ : ℕ) (M : ℝ) :
    smoothedCRTColumnPair A U e lam f T short v₁ v₂ M =
      ∑ d ∈ pairLabelCarrier (retainedLabelCarrier lam.support) T,
        smoothedRootColumnPair A U e lam f short v₁ v₂ (d (false, false)) (d (false, true))
          (d (true, false)) (d (true, true)) M := by
  classical
  unfold smoothedCRTColumnPair
  simp_rw [rootCRTColumn_pair_eq_labels, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rfl

theorem complex_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  simpa only [Complex.normSq_eq_norm_sq, Complex.star_def] using (Complex.mul_conj z).symm

theorem complex_smoothRowSquare (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (C : ℕ → ℕ → ℂ) :
    (smoothRowSquare M (fun u ↦ ∑ v ∈ V, β v * C u v) : ℂ) =
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, (β v₁ * star (β v₂)) *
        ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) * (C u v₁ * star (C u v₂)) := by
  classical
  unfold smoothRowSquare
  rw [complex_finset_sum]
  simp_rw [Complex.ofReal_mul, complex_norm_sq, star_sum, sum_mul_sum, star_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v₁ hv₁
  rw [sum_comm]
  apply sum_congr rfl
  intro v₂ hv₂
  apply sum_congr rfl
  intro u hu
  rw [DICutoff.schwartzPhi_apply]
  ring

/-- Complete finite dispersion of the actual signed divisor-tuple column
after the moving HB window has been separated. -/
theorem smoothRootCRTColumn_eq_full_labels {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    (smoothRowSquare M (fun u ↦ ∑ v ∈ V, β v * rootCRTColumn A U e lam f T short u v) : ℂ) =
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, (β v₁ * star (β v₂)) *
        ∑ d ∈ pairLabelCarrier (retainedLabelCarrier lam.support) T,
          smoothedRootColumnPair A U e lam f short v₁ v₂ (d (false, false)) (d (false, true))
            (d (true, false)) (d (true, true)) M := by
  rw [complex_smoothRowSquare]
  apply sum_congr rfl
  intro v₁ hv₁
  apply sum_congr rfl
  intro v₂ hv₂
  rw [← smoothedCRTColumnPair_eq_labels]
  rfl

end

end Erdos287.PairPrimeMoment
