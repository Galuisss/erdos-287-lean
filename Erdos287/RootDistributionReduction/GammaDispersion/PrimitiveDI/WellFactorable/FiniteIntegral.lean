import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section
open Finset MeasureTheory
open scoped Classical

theorem sharedShort_triple_sum_integral {α ι κ ν : Type*} [MeasurableSpace α]
    (μ : Measure α) (Ps : Finset ι) (Ms : Finset κ) (Ts : Finset ν)
    (F : ι → κ → ν → α → ℂ)
    (hF : ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, Integrable (F p m t) μ) :
    (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, ∫ q, F p m t q ∂μ) =
      ∫ q, ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t q ∂μ := by
  calc
    _ = ∑ p ∈ Ps, ∑ m ∈ Ms, ∫ q, ∑ t ∈ Ts, F p m t q ∂μ := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro m hm
      exact (integral_finsetSum Ts (fun t ht ↦ hF p hp m hm t ht)).symm
    _ = ∑ p ∈ Ps, ∫ q, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t q ∂μ := by
      apply sum_congr rfl
      intro p hp
      exact (integral_finsetSum Ms (fun m hm ↦ integrable_finsetSum Ts (fun t ht ↦ hF p hp m hm t ht))).symm
    _ = _ := (integral_finsetSum Ps (fun p hp ↦ integrable_finsetSum Ms
      (fun m hm ↦ integrable_finsetSum Ts (fun t ht ↦ hF p hp m hm t ht)))).symm

end
end Erdos287.PairPrimeMoment
