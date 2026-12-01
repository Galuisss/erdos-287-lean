import Erdos287.RootDistributionReduction.PrefixZeroMode.FiniteAbel
import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem monotone_antitone_product_step {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₁ : 0 ≤ b₁) (hb₁' : b₁ ≤ 1)
    (ha : a₀ ≤ a₁) (hb : b₁ ≤ b₀) (ha₀' : a₀ ≤ 1) :
    |a₁ * b₁ - a₀ * b₀| ≤ (a₁ - a₀) + (b₀ - b₁) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) hb₁
  have h₂ := mul_nonneg ha₀ (sub_nonneg.mpr hb)
  have h₃ := mul_le_of_le_one_right (sub_nonneg.mpr ha) hb₁'
  have h₄ := mul_le_of_le_one_left (sub_nonneg.mpr hb) ha₀'
  have he : a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ - a₀ * (b₀ - b₁) := by ring
  rw [he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two inward monotone edges have a width-independent discrete variation budget. -/
theorem monotone_antitone_product_variation (a b : ℕ → ℝ)
    (ha : Monotone a) (hb : Antitone b)
    (ha01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (hb01 : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    {L U : ℕ} (hLU : L ≤ U) :
    (∑ n ∈ Ico L U, |a (n + 1) * b (n + 1) - a n * b n|) ≤ 2 := by
  calc
    _ ≤ ∑ n ∈ Ico L U, ((a (n + 1) - a n) + (b n - b (n + 1))) := by
      apply sum_le_sum
      intro n hn
      exact monotone_antitone_product_step (ha01 n).1
        (hb01 (n + 1)).1 (hb01 (n + 1)).2 (ha (Nat.le_succ n))
        (hb (Nat.le_succ n)) (ha01 n).2
    _ = (a U - a L) + (b L - b U) := by
      rw [sum_add_distrib, sum_Ico_sub a hLU]
      have ht : (∑ n ∈ Ico L U, (b n - b (n + 1))) = b L - b U := by
        simpa only [neg_sub_neg] using sum_Ico_sub (fun n ↦ -b n) hLU
      rw [ht]
    _ ≤ 2 := by linarith [(ha01 U).2, (ha01 L).1, (hb01 L).2, (hb01 U).1]

theorem typeILongCutoff_product_variation (r : ℕ) {w u : ℝ} (hw : 0 < w)
    (hu : 0 ≤ u) (L R : ℝ) {J K : ℕ} (hJK : J ≤ K) :
    (∑ n ∈ Ico J K,
      |typeILongCutoff r w L R (u * (n + 1)) - typeILongCutoff r w L R (u * n)|) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ KernelIntegrals.averagedCutoff r ((L + w - u * n) / w)
  let b : ℕ → ℝ := fun n ↦ KernelIntegrals.averagedCutoff r ((u * n - (R - w)) / w)
  have ha : Monotone a := by
    intro m n hmn
    apply KernelIntegrals.averagedCutoff_antitone r
    apply div_le_div_of_nonneg_right _ hw.le
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hu
    linarith
  have hb : Antitone b := by
    intro m n hmn
    apply KernelIntegrals.averagedCutoff_antitone r
    apply div_le_div_of_nonneg_right _ hw.le
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hu
    linarith
  convert monotone_antitone_product_variation a b ha hb
    (fun n ↦ KernelIntegrals.averagedCutoff_bounds r _) (fun n ↦ KernelIntegrals.averagedCutoff_bounds r _) hJK using 1
  simp only [a, b, typeILongCutoff, Nat.cast_add, Nat.cast_one]

/-- Exact prefix expansion costs at most three for each actual product cutoff. -/
theorem typeILongCutoff_prefixAtom_l1 (r : ℕ) {w u : ℝ} (hw : 0 < w)
    (hu : 0 ≤ u) (L R : ℝ) (N : ℕ) :
    (∑ k ∈ Icc 1 N,
      ‖prefixAtom (fun n ↦ (typeILongCutoff r w L R (u * n) : ℂ)) N k‖) ≤ 3 := by
  classical
  by_cases hN : 1 ≤ N
  · rw [prefixAtom_l1 _ hN]
    have hend : ‖(typeILongCutoff r w L R (u * N) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (typeILongCutoff_bounds r w L R _).1]
      exact (typeILongCutoff_bounds r w L R _).2
    have hvar := typeILongCutoff_product_variation r hw hu L R hN
    have he : (∑ k ∈ Ico 1 N,
        ‖(typeILongCutoff r w L R (u * (k + 1)) : ℂ) - (typeILongCutoff r w L R (u * k) : ℂ)‖) =
        ∑ k ∈ Ico 1 N,
          |typeILongCutoff r w L R (u * (k + 1)) - typeILongCutoff r w L R (u * k)| := by
      apply sum_congr rfl
      intro k hk
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [Nat.cast_add, Nat.cast_one] at he hvar ⊢
    rw [he]
    linarith
  · have hz : N = 0 := by omega
    simp [hz]

end

end Erdos287.PairPrimeMoment
