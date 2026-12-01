import Erdos287.RootDistributionReduction.UnitRootLabelMoments.RatioFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem ratioGcdFibre_nonnegative_mean_le (A B R J H : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (hsmall : ∀ r ∈ S, Nat.gcd (A * r) B ≤ H)
    (E : ℕ → ℝ) (hE : ∀ g ∈ Icc 1 H, 0 ≤ E g) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) * E (Nat.gcd (A * r) B)) ≤
      (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) * ∑ g ∈ Icc 1 H, E g := by
  let C : ℝ := ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
    (1 + Real.log R) ^ (2 ^ J)
  let w : ℕ → ℝ := fun r ↦ (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hmap (r : ℕ) (hr : r ∈ S) : Nat.gcd (A * r) B ∈ Icc 1 H :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hB, hsmall r hr⟩
  have hfibre (g : ℕ) (hg : g ∈ Icc 1 H) :
      (∑ r ∈ S with Nat.gcd (A * r) B = g, w r) ≤ C := by
    by_cases hgd : g ∣ B
    · exact ratioGcdFibre_divisor_lcm_uniform_subfamily_le A B g R J hA hB
        (mem_Icc.mp hg).1 hgd _ (fun r hr ↦
          mem_filter.mpr ⟨hS (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩)
    · have hempty : S.filter (fun r ↦ Nat.gcd (A * r) B = g) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact hgd ((mem_filter.mp hr).2 ▸ Nat.gcd_dvd_right (A * r) B)
      rw [hempty, sum_empty]
      exact hC
  calc
    _ = ∑ g ∈ Icc 1 H, (∑ r ∈ S with Nat.gcd (A * r) B = g, w r) * E g := by
      symm
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      simp [eq_comm, hmap r hr, w]
    _ ≤ ∑ g ∈ Icc 1 H, C * E g := sum_le_sum fun g hg ↦
      mul_le_mul_of_nonneg_right (hfibre g hg) (hE g hg)
    _ = _ := by rw [← mul_sum]

end

end Erdos287.PairPrimeMoment
