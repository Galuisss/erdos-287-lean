import Mathlib.MeasureTheory.Integral.Prod

/-! Finite Gram expansion of an explicitly integrable kernel model. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open MeasureTheory

theorem finiteGram_integral {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (A : ι → ι → α → ℂ) (f : ι → β → ℂ) (M : α → ℂ)
    (hM : ∀ x, M x = ∑ i, ∑ j, A i j x)
    (hA : ∀ i j, Integrable (A i j) μ)
    (hf : ∀ i j, Integrable (fun x => f i x * f j x) ν)
    (hGram : ∀ i j, (∫ x, A i j x ∂μ) = ∫ x, f i x * f j x ∂ν) :
    (∫ x, M x ∂μ) = ∫ x, (∑ i, f i x) ^ 2 ∂ν := by
  classical
  have heq (x : β) : (∑ i, f i x) ^ 2 = ∑ i, ∑ j, f i x * f j x := by
    rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hM, heq]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hA i j),
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hA i j),
    integral_finsetSum Finset.univ (fun j _ => hf i j)]
  exact Finset.sum_congr rfl (fun j _ => hGram i j)

end

end Erdos287.SieveModelIntegral
