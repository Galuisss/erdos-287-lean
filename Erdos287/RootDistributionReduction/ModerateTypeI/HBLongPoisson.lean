import Erdos287.RootDistributionReduction.ModerateTypeI.LongPoisson
import Erdos287.RootDistributionReduction.ModerateTypeI.PowerWidth
import Erdos287.RootDistributionReduction.ModerateTypeI.LongLogCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

def typeIHBLongSchwartz (r : ℕ) {w : ℝ} (hw : 0 < w) (j i L R : ℕ) (hL : 0 < L) : 𝓢(ℝ, ℂ) :=
  if i = j + (j - 1) then typeILogLongSchwartz r hw L R (by exact_mod_cast hL)
  else typeILongSchwartz r hw L R

theorem typeIHBLongSchwartz_apply (r : ℕ) {w : ℝ} (hw : 0 < w)
    (j i L R : ℕ) (hL : 0 < L) (u : ℝ) :
    typeIHBLongSchwartz r hw j i L R hL u =
      (if i = j + (j - 1) then (Real.log u : ℂ) else 1) * (typeILongCutoff r w L R u : ℂ) := by
  unfold typeIHBLongSchwartz
  split_ifs <;> simp only [typeILogLongSchwartz_apply, typeILongSchwartz_apply, one_mul]

theorem typeIHBLongSchwartz_zero (r : ℕ) {w : ℝ} (hw : 0 < w)
    (j i L R : ℕ) (hL : 0 < L) {u : ℝ} (hu : u ≤ L ∨ (R : ℝ) ≤ u) :
    typeIHBLongSchwartz r hw j i L R hL u = 0 := by
  rw [typeIHBLongSchwartz_apply]
  rcases hu with hu | hu
  · rw [typeILongCutoff_zero_left r hw hu, Complex.ofReal_zero, mul_zero]
  · rw [typeILongCutoff_zero_right r hw hu, Complex.ofReal_zero, mul_zero]

attribute [local irreducible] sieveDimension M26

theorem actualTypeILongSmooth_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (r : ℕ) {w : ℝ} (hw : 0 < w) (Y j i : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (L R : ℕ → ℕ) (hL : ∀ v, 0 < L v) (hR : ∀ v, R v ≤ Y) :
    actualTypeILongSmooth A e N hN f S r w (Icc 1 Y) V
      (fun u ↦ if i = j + (j - 1) then (Real.log u : ℂ) else 1) β L R =
      ∑ v ∈ V, β v * ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIHBLongSchwartz r hw j i (L v) (R v) (hL v)) p.1 p.2 v := by
  classical
  unfold actualTypeILongSmooth
  apply sum_congr rfl
  intro v hv
  congr 1
  let ψ := typeIHBLongSchwartz r hw j i (L v) (R v) (hL v)
  have hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0 := by
    intro x hx
    apply typeIHBLongSchwartz_zero r hw j i (L v) (R v) (hL v)
    rcases hx with hx | hx
    · exact Or.inl (hx.le.trans (Nat.cast_nonneg _))
    · exact Or.inr ((show (R v : ℝ) ≤ Y by exact_mod_cast hR v).trans hx.le)
  calc
    _ = ∑ u ∈ Icc 1 Y, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_congr rfl
      intro u hu
      dsimp only [ψ]
      rw [typeIHBLongSchwartz_apply]
    _ = ∑ u ∈ Icc 0 Y, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_subset (by intro u hu; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hu).2⟩)
      intro u hu hnot
      have hu0 : u = 0 := by
        have hh := mem_Icc.mp hu
        have hn : ¬(1 ≤ u ∧ u ≤ Y) := by simpa only [mem_Icc] using hnot
        omega
      subst u
      have hz : ψ 0 = 0 := typeIHBLongSchwartz_zero r hw j i (L v) (R v) (hL v) (Or.inl (Nat.cast_nonneg _))
      rw [Nat.cast_zero, hz, zero_mul]
    _ = _ := actualUnitPointOnPairs_schwartz_poisson A e N hN f S ψ Y v hψ

end

end Erdos287.PairPrimeMoment
