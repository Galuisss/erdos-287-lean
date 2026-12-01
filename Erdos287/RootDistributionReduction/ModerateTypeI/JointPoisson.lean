import Erdos287.RootDistributionReduction.ModerateTypeI.JointSchwartz
import Erdos287.RootDistributionReduction.ModerateTypeI.HBJointSmoothing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem actualTypeIJointSmooth_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (r : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ) (hwX : 0 < wX)
    (B j i : ℕ) (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ)
    (L R X Y : ℕ) (hL : 0 < L) (hYB : Y ≤ B) :
    actualTypeIJointSmooth A e N hN f S r wM wX (Icc 1 B) V
      (fun u ↦ if i = j + (j - 1) then (Real.log u : ℂ) else 1) β L R X Y =
      ∑ v ∈ V, β v * ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIJointSchwartz r hwM wX j i L R hL X Y v) p.1 p.2 v := by
  classical
  unfold actualTypeIJointSmooth
  apply sum_congr rfl
  intro v hv
  congr 1
  let ψ := typeIJointSchwartz r hwM wX j i L R hL X Y v
  have hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0 := by
    intro x hx
    dsimp only [ψ]
    rw [typeIJointSchwartz_apply, typeIJointCutoff]
    rcases hx with hx | hx
    · rw [typeILongCutoff_zero_left r hwM (hx.le.trans (Nat.cast_nonneg _)), zero_mul,
        Complex.ofReal_zero, mul_zero]
    · have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hV v hv
      have hx0 : 0 ≤ x := (Nat.cast_nonneg B).trans hx.le
      have hyx : (Y : ℝ) ≤ x * v := calc
        (Y : ℝ) ≤ (B : ℝ) := by exact_mod_cast hYB
        _ ≤ x := hx.le
        _ ≤ x * v := le_mul_of_one_le_right hx0 hv1
      have hz : typeILongCutoff r wX X Y (x * v) = 0 := by
        exact typeILongCutoff_zero_right r hwX hyx
      rw [hz, mul_zero, Complex.ofReal_zero, mul_zero]
  calc
    _ = ∑ u ∈ Icc 1 B, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_congr rfl
      intro u hu
      dsimp only [ψ]
      rw [typeIJointSchwartz_apply]
    _ = ∑ u ∈ Icc 0 B, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_subset (by intro u hu; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hu).2⟩)
      intro u hu hnot
      have hu0 : u = 0 := by
        have hh := mem_Icc.mp hu
        have hn : ¬(1 ≤ u ∧ u ≤ B) := by simpa only [mem_Icc] using hnot
        omega
      subst u
      have hz : ψ 0 = 0 := by
        dsimp only [ψ]
        rw [typeIJointSchwartz_apply, typeIJointCutoff, typeILongCutoff_zero_left r hwM (Nat.cast_nonneg _),
          zero_mul, Complex.ofReal_zero, mul_zero]
      rw [Nat.cast_zero, hz, zero_mul]
    _ = _ := actualUnitPointOnPairs_schwartz_poisson A e N hN f S ψ B v hψ

end

end Erdos287.PairPrimeMoment
