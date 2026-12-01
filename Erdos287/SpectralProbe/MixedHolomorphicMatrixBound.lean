import Erdos287.SpectralProbe.MixedHolomorphicColumns
import Erdos287.SpectralProbe.HolomorphicWeightBudget
import Erdos287.DoubleHeight.MixedNeumannPetersson

/-! The complete actual mixed holomorphic spectrum, with sharp two-column all-weight budgets. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform HolomorphicPoincare HolomorphicSieve DoubleHeight
open scoped ComplexConjugate

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def mixedNeumannColumnTerm {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  neumannPeterssonWeight g k *
    ∑' j : (nativeSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        ((∑ n ∈ J, b n * spectralCoefficient ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j) n) *
          conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu
            ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))

def mixedNeumannColumnPairing {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, mixedNeumannColumnTerm w hu g I J a b k

lemma norm_mixedNeumannColumnTerm_le {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) (k : ℕ) :
    ‖mixedNeumannColumnTerm w hu g I J a b k‖ ≤ ‖neumannPeterssonWeight g k‖ *
      (400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2)) := by
  unfold mixedNeumannColumnTerm
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  exact norm_mixed_holomorphic_columns_le w hu (nativeSpectralBasis (u * v) (2 * k + 2))
    I J a b hP hQ hn hm hnP hmQ

lemma summable_norm_mixedNeumannColumnTerm {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun k : ℕ => ‖mixedNeumannColumnTerm w hu g I J a b k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_mixedNeumannColumnTerm_le w hu g I J a b hP hQ hn hm hnP hmQ)
    ((summable_norm_neumannPeterssonWeight g).mul_right _)

theorem mixedNeumannColumnPairing_bound {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖mixedNeumannColumnPairing w hu g I J a b‖ ≤
      400 * derivativeBudget g * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let C := 400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs := summable_norm_mixedNeumannColumnTerm w hu g I J a b hP hQ hn hm hnP hmQ
  calc
    _ ≤ ∑' k : ℕ, ‖mixedNeumannColumnTerm w hu g I J a b k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖neumannPeterssonWeight g k‖ * C := hs.tsum_le_tsum
      (norm_mixedNeumannColumnTerm_le w hu g I J a b hP hQ hn hm hnP hmQ)
      ((summable_norm_neumannPeterssonWeight g).mul_right C)
    _ = (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) * C := tsum_mul_right
    _ ≤ derivativeBudget g * C := mul_le_mul_of_nonneg_right (tsum_norm_neumannPeterssonWeight_le g) hC
    _ = _ := by dsimp [C]; ring

lemma summable_mixed_basis_pair {u v k n m : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) (B : NativeSpectralBasis (u * v) (k + 2))
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun j : B.index => (k.factorial : ℂ) *
      (spectralCoefficient (B.forms j) n * conj (spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))) := by
  have hP : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := summable_norm_mixed_holomorphic_columns w hu B {m} {n} (fun _ => 1) (fun _ => 1) hP hQ
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hm)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hn)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
  simpa only [Finset.sum_singleton, one_mul] using hs.of_norm

lemma summable_mixedNeumannSpectralTerm {u v n m : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun k : ℕ => neumannPeterssonWeight g k *
      ∑' j : (nativeSpectralBasis (u * v) (2 * (k + 1))).index,
        ((2 * (k + 1) - 2).factorial : ℂ) *
          (spectralCoefficient ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j) n *
            conj (spectralCoefficient (cuspTranslate w.inverse hu
              ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))) := by
  have hP : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := summable_norm_mixedNeumannColumnTerm w hu g {m} {n} (fun _ => 1) (fun _ => 1) hP hQ
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hm)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hn)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
  have hc := hs.of_norm
  change Summable (fun k : ℕ => mixedNeumannColumnTerm w hu g {m} {n} (fun _ => 1) (fun _ => 1) k) at hc
  simpa only [mixedNeumannColumnTerm, Finset.sum_singleton, one_mul] using hc

lemma mixedNeumannColumnTerm_eq_matrix {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m) (k : ℕ) :
    mixedNeumannColumnTerm w hu g I J a b k =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * (neumannPeterssonWeight g k *
        ∑' j : (nativeSpectralBasis (u * v) (2 * (k + 1))).index,
          ((2 * (k + 1) - 2).factorial : ℂ) *
            (spectralCoefficient ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j) n *
              conj (spectralCoefficient (cuspTranslate w.inverse hu
                ((nativeSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))) := by
  classical
  let B := nativeSpectralBasis (u * v) (2 * (k + 1))
  let f : ℂ := (2 * (k + 1) - 2).factorial
  let ρ : B.index → ℕ → ℂ := fun j n => spectralCoefficient (B.forms j) n
  let σ : B.index → ℕ → ℂ := fun j m => spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m
  have hs (n : ℕ) (hnJ : n ∈ J) (m : ℕ) (hmI : m ∈ I) :
      Summable (fun j : B.index => f * (ρ j n * conj (σ j m))) := by
    dsimp only [B, f, ρ, σ]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    exact summable_mixed_basis_pair w hu (nativeSpectralBasis (u * v) (2 * k + 2)) (hm n hnJ) (hn m hmI)
  have hexp (j : B.index) : f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m)) =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * (f * (ρ j n * conj (σ j m))) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ring
  have hi : (∑' j : B.index, f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m))) =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * ∑' j : B.index, f * (ρ j n * conj (σ j m)) := by
    calc
      _ = ∑' j : B.index, ∑ m ∈ I, ∑ n ∈ J,
          (star (a m) * b n) * (f * (ρ j n * conj (σ j m))) := tsum_congr hexp
      _ = _ := by
        rw [Summable.tsum_finsetSum (s := I) (fun m hmI =>
          summable_sum (fun n hnJ => (hs n hnJ m hmI).mul_left _))]
        apply Finset.sum_congr rfl
        intro m hmI
        rw [Summable.tsum_finsetSum (s := J) (fun n hnJ => (hs n hnJ m hmI).mul_left _)]
        simp only [tsum_mul_left]
  unfold mixedNeumannColumnTerm
  change neumannPeterssonWeight g k *
    (∑' j : B.index, f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m))) = _
  rw [hi]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmI
  apply Finset.sum_congr rfl
  intro n hnJ
  dsimp only [B, f, ρ, σ]
  ring

theorem mixedNeumannColumnPairing_eq_matrix {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m) :
    mixedNeumannColumnPairing w hu g I J a b =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m := by
  unfold mixedNeumannColumnPairing mixedNeumannHolomorphicSpectrum
  simp_rw [mixedNeumannColumnTerm_eq_matrix w hu g I J a b hn hm]
  rw [Summable.tsum_finsetSum (s := I) (fun m hmI => summable_sum (fun n hnJ =>
    (summable_mixedNeumannSpectralTerm w hu g (hm n hnJ) (hn m hmI)).mul_left _))]
  apply Finset.sum_congr rfl
  intro m hmI
  rw [Summable.tsum_finsetSum (s := J) (fun n hnJ =>
    (summable_mixedNeumannSpectralTerm w hu g (hm n hnJ) (hn m hmI)).mul_left _)]
  simp only [tsum_mul_left]

/-- Complete native mixed holomorphic spectrum at two independently sized Fourier columns. -/
theorem mixedNeumannHolomorphicSpectrum_bilinear_bound {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m‖ ≤
      400 * derivativeBudget g * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  rw [← mixedNeumannColumnPairing_eq_matrix w hu g I J a b hn hm]
  exact mixedNeumannColumnPairing_bound w hu g I J a b hP hQ hn hm hnP hmQ

end

end Erdos287.SpectralProbe
