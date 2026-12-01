import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset
open scoped Classical

theorem finite_wf_row_transport (S U Aux T V : Finset ℕ)
    (g α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (P : ℕ → ℕ → ℕ → Prop)
    [∀ r s a, Decidable (P r s a)] (C : ℕ → ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ s ∈ S, g s * ∑ u ∈ U, α u * ∑ a ∈ Aux, ∑ r ∈ T,
      if P r s a then C r s * ∑ v ∈ V, β u v * F r s a u v else 0) =
      ∑ u ∈ U, α u * ∑ v ∈ V, β u v * ∑ r ∈ T, ∑ s ∈ S,
        C r s * (g s * ∑ a ∈ Aux, if P r s a then F r s a u v else 0) := by
  classical
  simp only [ite_sum_zero, mul_sum]
  rw [sum_comm (s := S) (t := U)]
  apply sum_congr rfl
  intro u hu
  simp_rw [sum_comm (s := T) (t := V), sum_comm (s := Aux) (t := V)]
  rw [sum_comm (s := S) (t := V)]
  apply sum_congr rfl
  intro v hv
  simp_rw [sum_comm (s := Aux) (t := T)]
  rw [sum_comm (s := S) (t := T)]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro a ha
  split_ifs <;> ring

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
