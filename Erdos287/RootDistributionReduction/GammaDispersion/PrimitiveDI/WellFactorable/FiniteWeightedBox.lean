import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

theorem sharedShort_triple_sum_weighted {ι κ ν χ : Type*}
    (Ps : Finset ι) (Ms : Finset κ) (Ts : Finset ν) (I : Finset χ) (w : χ → ℝ) (F : ι → κ → ν → χ → ℝ) :
    (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, ∑ ξ ∈ I, w ξ * F p m t ξ) =
      ∑ ξ ∈ I, w ξ * ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t ξ := by
  let X := Ps ×ˢ (Ms ×ˢ Ts)
  have he := sum_comm (s := X) (t := I) (f := fun x ξ ↦ w ξ * F x.1 x.2.1 x.2.2 ξ)
  simpa only [X, sum_product, ← mul_sum] using he

theorem sharedShort_triple_weighted_box_le {ι κ ν χ : Type*}
    (Ps : Finset ι) (Ms : Finset κ) (Ts : Finset ν) (I : Finset χ)
    (w : χ → ℝ) (c : ι → κ → ν → ℝ) (F : ι → κ → ν → χ → ℝ)
    {C L B : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : ∀ ξ ∈ I, 0 ≤ w ξ) (hmass : (∑ ξ ∈ I, w ξ) ≤ L)
    (hc : ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, c p m t ≤ C)
    (hF : ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ∀ ξ ∈ I, 0 ≤ F p m t ξ)
    (hsource : ∀ ξ ∈ I, (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t ξ) ≤ B) :
    (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, c p m t * L * ∑ ξ ∈ I, w ξ * F p m t ξ) ≤ C * L ^ 2 * B := by
  have hweighted : (∑ ξ ∈ I, w ξ * ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t ξ) ≤ L * B := by
    calc
      _ ≤ ∑ ξ ∈ I, w ξ * B := sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left (hsource ξ hξ) (hw ξ hξ)
      _ = (∑ ξ ∈ I, w ξ) * B := (sum_mul I w B).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass hB
  calc
    _ ≤ ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, C * L * ∑ ξ ∈ I, w ξ * F p m t ξ := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro m hm
      apply sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc p hp m hm t ht) hL)
      exact sum_nonneg fun ξ hξ ↦ mul_nonneg (hw ξ hξ) (hF p hp m hm t ht ξ hξ)
    _ = C * L * ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, ∑ ξ ∈ I, w ξ * F p m t ξ := by
      simp only [mul_sum]
    _ = C * L * ∑ ξ ∈ I, w ξ * ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t ξ := by
      rw [sharedShort_triple_sum_weighted]
    _ ≤ C * L * (L * B) := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hC hL)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
