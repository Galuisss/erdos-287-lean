module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite complex matrix duality in squared norm. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open scoped ComplexConjugate

lemma norm_sum_mul_sq_le {ι : Type*} (I : Finset ι) (a c : ι → ℂ) :
    ‖∑ n ∈ I, a n * c n‖ ^ 2 ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2 := by
  calc
    _ ≤ (∑ n ∈ I, ‖a n‖ * ‖c n‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le I (fun n => a n * c n)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖c n‖)

theorem finite_matrix_duality {ι ν : Type*} (I : Finset ν) (J : Finset ι)
    (A : ι → ν → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ b : ι → ℂ, (∑ n ∈ I, ‖∑ j ∈ J, b j * A j n‖ ^ 2) ≤
      C * ∑ j ∈ J, ‖b j‖ ^ 2) (a : ν → ℂ) :
    (∑ j ∈ J, ‖∑ n ∈ I, a n * A j n‖ ^ 2) ≤ C * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let S : ι → ℂ := fun j => ∑ n ∈ I, a n * A j n
  let b : ι → ℂ := fun j => conj (S j)
  let d : ν → ℂ := fun n => ∑ j ∈ J, b j * A j n
  let s : ℝ := ∑ j ∈ J, ‖S j‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : (∑ j ∈ J, ‖b j‖ ^ 2) = s := by simp only [b, Complex.norm_conj, s]
  have hid : ∑ n ∈ I, a n * d n = (s : ℂ) := by
    simp only [d, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ J, S j * conj (S j) := by
        apply Finset.sum_congr rfl
        intro j hj
        change (∑ n ∈ I, a n * (b j * A j n)) =
          (∑ n ∈ I, a n * A j n) * conj (S j)
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [b]
        ring
      _ = _ := by simp only [Complex.mul_conj', s, Complex.ofReal_sum, Complex.ofReal_pow]
  have hcs := norm_sum_mul_sq_le I a d
  rw [hid, Complex.norm_of_nonneg hs] at hcs
  have hd : (∑ n ∈ I, ‖d n‖ ^ 2) ≤ C * s := by simpa only [d, hb] using hbound b
  have hmul := hcs.trans (mul_le_mul_of_nonneg_left hd
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  change s ≤ _
  by_cases hz : s = 0
  · rw [hz] at hd ⊢
    exact mul_nonneg hC (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · have hspos := lt_of_le_of_ne hs (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hspos).mp
    nlinarith [hmul]

end

end Erdos287.HolomorphicSieve
