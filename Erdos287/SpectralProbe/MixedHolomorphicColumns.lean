module

public import Erdos287.HolomorphicPoincare.ColumnPairingBound
public import Erdos287.HolomorphicSieve.CuspInverse

/-! Sharp native holomorphic cross-column bounds at two actual normalized cusps. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory HolomorphicSieve HolomorphicPoincare
open scoped ComplexConjugate

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma factorial_finite_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (S : Finset ι) (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    (k.factorial : ℝ) * (∑ j ∈ S,
      ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) ≤
      400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let A := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let B := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let c : ℝ := k.factorial
  let x : ι → ℝ := fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖
  let y : ι → ℝ := fun j => ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hx : c * (∑ j ∈ S, x j ^ 2) ≤ 400 * A := by
    simpa only [A, mul_assoc] using fixed_holomorphic_large_sieve_factorial
      (NeZero.pos N) f hf S I a hP hn hnP
  have hy : c * (∑ j ∈ S, y j ^ 2) ≤ 400 * B := by
    simpa only [B, mul_assoc] using fixed_holomorphic_large_sieve_factorial
      (NeZero.pos N) g hg S J b hQ hm hmQ
  have hxy := Finset.sum_mul_sq_le_sq_mul_sq S x y
  have hs : (c * ∑ j ∈ S, x j * y j) ^ 2 ≤
      (400 * Real.sqrt A * Real.sqrt B) ^ 2 := by
    calc
      _ = c ^ 2 * (∑ j ∈ S, x j * y j) ^ 2 := by ring
      _ ≤ c ^ 2 * ((∑ j ∈ S, x j ^ 2) * (∑ j ∈ S, y j ^ 2)) :=
        mul_le_mul_of_nonneg_left hxy (sq_nonneg c)
      _ = (c * (∑ j ∈ S, x j ^ 2)) * (c * (∑ j ∈ S, y j ^ 2)) := by ring
      _ ≤ (400 * A) * (400 * B) := mul_le_mul hx hy
        (mul_nonneg hc (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  exact (sq_le_sq₀ (mul_nonneg hc (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (by positivity)).mp hs

lemma summable_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) := by
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply summable_of_sum_le (c := (400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2)) / k.factorial)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro S
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using factorial_finite_cross_columns f g hf hg S I J a b hP hQ hn hm hnP hmQ

lemma factorial_full_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    (k.factorial : ℝ) * (∑' j,
      ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) ≤
      400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro S
  rw [← Finset.mul_sum]
  exact factorial_finite_cross_columns f g hf hg S I J a b hP hQ hn hm hnP hmQ

lemma summable_norm_mixed_holomorphic_columns {u v k : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u)
    (B : NativeSpectralBasis (u * v) (k + 2))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun j : B.index => ‖(k.factorial : ℂ) *
      ((∑ n ∈ J, b n * spectralCoefficient (B.forms j) n) *
        conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))‖) := by
  have hs := summable_cross_columns B.forms (fun j => cuspTranslate w.inverse hu (B.forms j))
    B.orthonormal (orthonormal_cuspTranslate w.inverse hu B.forms B.orthonormal)
    J I b a hQ hP hm hn hmQ hnP
  simpa only [norm_mul, Complex.norm_natCast, Complex.norm_conj,
    spectralCoefficient_eq_normalizedCoefficient] using hs.mul_left (k.factorial : ℝ)

theorem norm_mixed_holomorphic_columns_le {u v k : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u)
    (B : NativeSpectralBasis (u * v) (k + 2))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖∑' j : B.index, (k.factorial : ℂ) *
      ((∑ n ∈ J, b n * spectralCoefficient (B.forms j) n) *
        conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))‖ ≤
      400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  apply (norm_tsum_le_tsum_norm
    (summable_norm_mixed_holomorphic_columns w hu B I J a b hP hQ hn hm hnP hmQ)).trans
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_conj,
    spectralCoefficient_eq_normalizedCoefficient, tsum_mul_left]
  have hh := factorial_full_cross_columns B.forms (fun j => cuspTranslate w.inverse hu (B.forms j))
    B.orthonormal (orthonormal_cuspTranslate w.inverse hu B.forms B.orthonormal)
    J I b a hQ hP hm hn hmQ hnP
  convert hh using 1 <;> ring

end

end Erdos287.SpectralProbe
