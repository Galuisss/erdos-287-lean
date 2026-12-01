import Erdos287.SpectralProbe.HolomorphicBilinear

/-! The complete Neumann column pairing equals the original finite spectral matrix sum. -/

namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform HolomorphicPoincare
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

lemma summable_neumannSpectralTerm {Y : ℝ} (g : LogTest Y) {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun k : ℕ => neumannPeterssonWeight g k *
      ∑' i : (nativeSpectralBasis N (2 * (k + 1))).index,
        ((2 * (k + 1) - 2).factorial : ℂ) *
          (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) n *
            conj (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) m))) := by
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  have hd := (summable_norm_neumannPeterssonWeight g).of_norm.mul_right
    (if n = m then (1 : ℂ) else 0)
  apply (hd.add hs.prod).congr
  intro k
  rw [holomorphic_petersson_trace (N := N) (by omega : 1 ≤ k + 1) hn hm, mul_add]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr (fun q => (neumannPeterssonWeight_mul_kernel g n m k q).symm)

lemma neumannColumnTerm_eq_matrix {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (hn : ∀ n ∈ I, 0 < n) (k : ℕ) :
    neumannColumnTerm g N I a b k =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * (neumannPeterssonWeight g k *
        ∑' i : (nativeSpectralBasis N (2 * (k + 1))).index,
          ((2 * (k + 1) - 2).factorial : ℂ) *
            (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) n *
              conj (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) m))) := by
  classical
  let B := nativeSpectralBasis N (2 * (k + 1))
  let f : ℂ := (2 * (k + 1) - 2).factorial
  let ρ : B.index → ℕ → ℂ := fun i n => spectralCoefficient (B.forms i) n
  have hs (n : ℕ) (hnI : n ∈ I) (m : ℕ) (hmI : m ∈ I) :
      Summable (fun i : B.index => f * (ρ i n * conj (ρ i m))) :=
    (B.hasSum_normalized_petersson_trace (by omega : 1 ≤ k + 1) (hn n hnI) (hn m hmI)).summable
  have hexp (i : B.index) :
      f * ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n)) =
        ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * (f * (ρ i n * conj (ρ i m))) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hnI
    apply Finset.sum_congr rfl
    intro m hmI
    ring
  have hi : (∑' i : B.index, f *
      ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n))) =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) *
        ∑' i : B.index, f * (ρ i n * conj (ρ i m)) := by
    calc
      _ = ∑' i : B.index, ∑ n ∈ I, ∑ m ∈ I,
          (a n * conj (b m)) * (f * (ρ i n * conj (ρ i m))) := tsum_congr hexp
      _ = _ := by
        rw [Summable.tsum_finsetSum (s := I) (fun n hnI =>
          summable_sum (fun m hmI => (hs n hnI m hmI).mul_left _))]
        apply Finset.sum_congr rfl
        intro n hnI
        rw [Summable.tsum_finsetSum (s := I) (fun m hmI => (hs n hnI m hmI).mul_left _)]
        simp only [tsum_mul_left]
  unfold neumannColumnTerm
  change neumannPeterssonWeight g k * (∑' i : B.index, f *
      ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n))) = _
  rw [hi]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnI
  apply Finset.sum_congr rfl
  intro m hmI
  dsimp only [B, f, ρ]
  ring

lemma neumannColumnPairing_eq_matrix {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    neumannColumnPairing g N I a b =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * neumannHolomorphicSpectrum g N n m := by
  unfold neumannColumnPairing neumannHolomorphicSpectrum
  simp_rw [neumannColumnTerm_eq_matrix g I a b hn]
  rw [Summable.tsum_finsetSum (s := I) (fun n hnI =>
    summable_sum (fun m hmI =>
      (summable_neumannSpectralTerm g (N := N) (hn n hnI) (hn m hmI)).mul_left _))]
  apply Finset.sum_congr rfl
  intro n hnI
  rw [Summable.tsum_finsetSum (s := I) (fun m hmI =>
    (summable_neumannSpectralTerm g (N := N) (hn n hnI) (hn m hmI)).mul_left _)]
  simp only [tsum_mul_left]

theorem neumannHolomorphicSpectrum_bilinear_bound {Y : ℝ} (g : LogTest Y)
    {N : ℕ} [NeZero N] (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * neumannHolomorphicSpectrum g N n m‖ ≤
      400 * derivativeBudget g * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  rw [← neumannColumnPairing_eq_matrix g I a b hn]
  exact neumannColumnPairing_bound g I a b hP hn hnP

end
end Erdos287.SpectralProbe
