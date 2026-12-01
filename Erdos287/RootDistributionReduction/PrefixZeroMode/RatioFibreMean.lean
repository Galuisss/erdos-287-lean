import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioMean
import Erdos287.RootDistributionReduction.UnitRootLabelMoments.RatioFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem ratioGcdFibre_small_mean_le (A B R J M H : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R)
    (hsmall : ∀ r ∈ S, Nat.gcd (A * r) B ≤ H)
    (a b : ℕ → ℂ) (ρ : ∀ r : ℕ, (ZMod (Nat.gcd (A * r) B))ˣ) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
      ‖ratioError (Icc 1 M) (Icc 1 M) a b (Nat.gcd (A * r) B) (ρ r)‖) ≤
      (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) * ratioMean a b M H := by
  let C : ℝ := ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
    (1 + Real.log R) ^ (2 ^ J)
  let w : ℕ → ℝ := fun r ↦ (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hw (r : ℕ) : 0 ≤ w r := by dsimp only [w]; positivity
  have hgp (r : ℕ) : 0 < Nat.gcd (A * r) B := Nat.gcd_pos_of_pos_right _ hB
  have hmap (r : ℕ) (hr : r ∈ S) : Nat.gcd (A * r) B ∈ Icc 1 H :=
    mem_Icc.mpr ⟨hgp r, hsmall r hr⟩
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
  have hmax (g : ℕ) (hg : g ∈ Icc 1 H) : 0 ≤ maximalRatioError a b M g := by
    letI : NeZero g := ⟨by have hh := (mem_Icc.mp hg).1; omega⟩
    exact (norm_nonneg _).trans (norm_ratioError_le_maximal a b M g 1)
  calc
    _ ≤ ∑ r ∈ S, w r * maximalRatioError a b M (Nat.gcd (A * r) B) := by
      apply sum_le_sum
      intro r hr
      letI : NeZero (Nat.gcd (A * r) B) := ⟨(hgp r).ne'⟩
      exact mul_le_mul_of_nonneg_left (norm_ratioError_le_maximal a b M _ (ρ r)) (hw r)
    _ = ∑ g ∈ Icc 1 H, (∑ r ∈ S with Nat.gcd (A * r) B = g, w r) * maximalRatioError a b M g := by
      symm
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      simp [eq_comm, hmap r hr]
    _ ≤ ∑ g ∈ Icc 1 H, C * maximalRatioError a b M g := by
      apply sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_right (hfibre g hg) (hmax g hg)
    _ = _ := by rw [← mul_sum]; rfl

end

end Erdos287.PairPrimeMoment
