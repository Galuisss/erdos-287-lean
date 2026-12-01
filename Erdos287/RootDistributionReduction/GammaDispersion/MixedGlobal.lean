import Erdos287.RootDistributionReduction.GammaDispersion.MixedSymmetry

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

theorem nonzero_tsum_finset_weighted {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (F : ι → ℤ → ℂ) (hF : ∀ i ∈ I, Summable (F i)) :
    (∑' h : ℤ, if h = 0 then 0 else ∑ i ∈ I, a i * F i h) =
      ∑ i ∈ I, a i * ∑' h : ℤ, if h = 0 then 0 else F i h := by
  calc
    _ = ∑' h : ℤ, ∑ i ∈ I, a i * (if h = 0 then 0 else F i h) := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0
      · simp only [hh, ite_true, mul_zero, sum_const_zero]
      · simp only [hh, ite_false]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun i hi ↦ (summable_nonzero_frequency (hF i hi)).mul_left (a i))]
      simp only [tsum_mul_left]

theorem finite_root_pair_mixed_nonzero {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (Y : ℕ) (mode : Bool × Bool)
    (hmode : mode = (true, false) ∨ mode = (false, true)) {M B J D Q : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 < D)
    (hc : ∀ i, (c i).Coprime (q i)) (hqQ : ∀ i, (q i : ℝ) ≤ Q)
    (hreal : ∀ m ∈ V, ∀ n ∈ V, ∀ x, star (ψ m n x) = ψ m n x)
    (hψ : ∀ m ∈ V, ∀ n ∈ V, ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ m n x = 0)
    (hbound : ∀ m ∈ V, ∀ n ∈ V, ∀ u ∈ Icc 0 Y, ‖ψ m n u‖ ≤ 1)
    (hI : ∀ m ∈ V, ∀ n ∈ V, (∫ x : ℝ, ‖ψ m n x‖) ≤ J)
    (htwo : ∀ m ∈ V, ∀ n ∈ V,
      M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ m n : ℝ → ℂ) x‖) ≤ M * B) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
        β m * star (β n) * pairDispersionFrequency mode (ψ m n)
          (q i) (q z) (c i) (c z) m n h‖ ≤
      (4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q) *
        (∑ i, ‖C i‖ * totientDivisorSquare (q i)) ^ (2 : ℕ) * (∑ m ∈ V, ‖β m‖) ^ (2 : ℕ) := by
  let I : Finset (ι × (ι × (ℕ × ℕ))) := univ ×ˢ (univ ×ˢ (V ×ˢ V))
  let a := fun p : ι × (ι × (ℕ × ℕ)) ↦ (C p.1 * star (C p.2.1)) * (β p.2.2.1 * star (β p.2.2.2))
  let K := fun (p : ι × (ι × (ℕ × ℕ))) (h : ℤ) ↦
    pairDispersionFrequency mode (ψ p.2.2.1 p.2.2.2)
      (q p.1) (q p.2.1) (c p.1) (c p.2.1) p.2.2.1 p.2.2.2 h
  let E := 4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q
  have he (h : ℤ) : (∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
      β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z) (c i) (c z) m n h) =
      ∑ p ∈ I, a p * K p h := by
    simp only [I, a, K, sum_product, mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [he]
  rw [nonzero_tsum_finset_weighted I a K (fun p hp ↦ pairDispersionFrequency_summable _ _ _ _ _ _ _ _)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ I, ‖a p‖ * (E * totientDivisorSquare (q p.1) * totientDivisorSquare (q p.2.1)) := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul]
      have hmem := mem_product.mp (mem_product.mp (mem_product.mp hp).2).2
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rcases hmode with hmode | hmode
      · subst mode
        exact pairMixedNonzero_separated (ψ p.2.2.1 p.2.2.2) Y _ _ _ _ _ _ (hc p.1)
          hM hB hJ hD (hqQ p.1) (hψ _ hmem.1 _ hmem.2) (hbound _ hmem.1 _ hmem.2)
          (hI _ hmem.1 _ hmem.2) (htwo _ hmem.1 _ hmem.2)
      · subst mode
        exact pairMixedNonzero_reverse_separated (ψ p.2.2.1 p.2.2.2) Y _ _ _ _ _ _ (hc p.2.1)
          hM hB hJ hD (hqQ p.2.1) (hreal _ hmem.1 _ hmem.2) (hψ _ hmem.1 _ hmem.2)
          (hbound _ hmem.1 _ hmem.2) (hI _ hmem.1 _ hmem.2) (htwo _ hmem.1 _ hmem.2)
    _ = _ := by
      simp only [I, a, sum_product, norm_mul, norm_star]
      rw [pow_two (∑ i, ‖C i‖ * totientDivisorSquare (q i)), pow_two (∑ m ∈ V, ‖β m‖)]
      simp only [mul_sum, sum_mul]
      rw [finite_root_pair_columns V (fun i z m n ↦ ‖C i‖ * ‖C z‖ * (‖β m‖ * ‖β n‖) *
        (E * totientDivisorSquare (q i) * totientDivisorSquare (q z)))]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      dsimp only [E]
      ring

end

end Erdos287.PairPrimeMoment
