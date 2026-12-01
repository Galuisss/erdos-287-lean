import Erdos287.ClassicalDI.FirstPoisson.Family

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset
open Erdos287.PairPrimeMoment

theorem firstRootFamily_summable_norm {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (fun h : ℤ ↦ ‖∑ a ∈ S, C a * nonzeroFrequency M q (c a) V β h‖) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (summable_zero : Summable (fun _h : ℤ ↦ (0 : ℝ)))
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun h ↦ norm_add_le (C a * nonzeroFrequency M q (c a) V β h) _)
    simpa only [norm_mul] using
      ((nonzeroFrequency_summable_norm hM q (c a) V β).mul_left ‖C a‖).add ih

end
end Erdos287.ClassicalDI.FirstPoisson
