module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Exact finite arithmetic regrouping under a genuine integrable frequency integral. -/

@[expose] public section

namespace Erdos287.DIMellin

open MeasureTheory

theorem integrable_weighted_triple_sum {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (w : ι → ℂ) (c : ι → κ → ρ → ℂ) (f : ι → κ → ρ → ℂ → ℂ)
    (hf : ∀ i j k, Integrable (f i j k)) :
    Integrable (fun ξ : ℂ => ∑ i, w i * ∑ j, ∑ k, c i j k * f i j k ξ) ∧
      (∫ ξ : ℂ, ∑ i, w i * ∑ j, ∑ k, c i j k * f i j k ξ) =
        ∑ i, w i * ∑ j, ∑ k, c i j k * ∫ ξ : ℂ, f i j k ξ := by
  classical
  have hj (i : ι) (j : κ) : Integrable (fun ξ : ℂ => ∑ k, c i j k * f i j k ξ) :=
    integrable_finsetSum _ (fun k _ => (hf i j k).const_mul _)
  have hi (i : ι) : Integrable (fun ξ : ℂ => w i * ∑ j, ∑ k, c i j k * f i j k ξ) :=
    (integrable_finsetSum _ (fun j _ => hj i j)).const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i hiI
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hj i j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hjJ
  rw [integral_finsetSum _ (fun k _ => (hf i j k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k hkK
  exact integral_const_mul _ _

end Erdos287.DIMellin
