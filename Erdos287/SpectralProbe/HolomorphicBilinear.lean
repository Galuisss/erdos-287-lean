import Erdos287.SpectralProbe.HolomorphicWeightBudget
import Erdos287.HolomorphicPoincare.ColumnPairingBound

/-! A complete all-even-weight native holomorphic column estimate for the DI test. -/

namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform HolomorphicPoincare
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def neumannColumnTerm {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  neumannPeterssonWeight g k *
    ∑' j : (nativeSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        ((∑ n ∈ I, a n * spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms j) n) *
          conj (∑ n ∈ I, b n * spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms j) n))

def neumannColumnPairing {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) : ℂ := ∑' k : ℕ, neumannColumnTerm g N I a b k

lemma norm_neumannColumnTerm_le {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (k : ℕ) :
    ‖neumannColumnTerm g N I a b k‖ ≤ ‖neumannPeterssonWeight g k‖ *
      (400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)) := by
  unfold neumannColumnTerm
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  exact (nativeSpectralBasis N (2 * k + 2)).norm_factorial_columnPairing_le I a b hP hn hnP

lemma summable_norm_neumannColumnTerm {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun k : ℕ => ‖neumannColumnTerm g N I a b k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_neumannColumnTerm_le g I a b hP hn hnP)
    ((summable_norm_neumannPeterssonWeight g).mul_right _)

/-- The actual complete Neumann spectrum costs `400 D_g (1+P/N)` for two coefficient columns. -/
theorem neumannColumnPairing_bound {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖neumannColumnPairing g N I a b‖ ≤
      400 * derivativeBudget g * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  let C : ℝ := 400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs := summable_norm_neumannColumnTerm (N := N) g I a b hP hn hnP
  calc
    _ ≤ ∑' k : ℕ, ‖neumannColumnTerm g N I a b k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖neumannPeterssonWeight g k‖ * C :=
      hs.tsum_le_tsum (norm_neumannColumnTerm_le g I a b hP hn hnP)
        ((summable_norm_neumannPeterssonWeight g).mul_right C)
    _ = (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) * C := tsum_mul_right
    _ ≤ derivativeBudget g * C :=
      mul_le_mul_of_nonneg_right (tsum_norm_neumannPeterssonWeight_le g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.SpectralProbe
