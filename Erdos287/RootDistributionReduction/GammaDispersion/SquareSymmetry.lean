import Erdos287.RootDistributionReduction.GammaDispersion.SquareDecomposition

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

theorem pairProductSchwartz_swap (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w L R : ℝ) (m n : ℕ) :
    pairProductSchwartz rPhi r hM w L R w L R m n =
      pairProductSchwartz rPhi r hM w L R w L R n m := by
  ext u
  simp only [pairProductSchwartz_apply]
  ring

theorem pairSquareNonzero_swap (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hreal : ∀ x, star (ψ x) = ψ x)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (pairDispersionResidue (true, true) q₁ q₂ c₁ c₂ m n) =
      star (periodicSchwartzNonzero ψ (Nat.lcm q₂ q₁) (pairDispersionResidue (true, true) q₂ q₁ c₂ c₁ n m)) := by
  unfold pairDispersionResidue
  simp only [ite_true]
  rw [periodicSchwartzNonzero_modulus_congr ψ (Nat.lcm q₂ q₁) (Nat.lcm q₁ q₂)
    (Nat.lcm_comm q₂ q₁) (fun u ↦ productResidueCount q₂ c₂ n u * star (productResidueCount q₁ c₁ m u))]
  rw [← periodicSchwartzNonzero_star ψ Y _ _ hreal hψ]
  congr 1
  funext z
  rw [star_mul, star_star]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualGammaSquareColumn_star {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (m n : ℕ) :
    actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R m n =
      star (actualGammaSquareColumnNonzero A e hN L₀ R₀ P rPhi r hM w L R n m) := by
  have hreal : ∀ x : ℝ, star (pairProductSchwartz rPhi r hM w L R w L R m n x) =
      pairProductSchwartz rPhi r hM w L R w L R m n x := by
    intro x
    change star (pairProductCutoff rPhi r M w L R w L R m n x : ℂ) =
      (pairProductCutoff rPhi r M w L R w L R m n x : ℂ)
    simp
  have hψ := pairProductSchwartz_zero rPhi r hM w L R w L R m n ⌈5 * M⌉₊ (Nat.le_ceil _)
  unfold actualGammaSquareColumnNonzero
  rw [pairProductSchwartz_swap rPhi r hM w L R n m]
  simp only [star_sum, star_mul, star_star]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  rw [pairSquareNonzero_swap _ ⌈5 * M⌉₊ _ _ _ _ m n hreal hψ]
  ring

end

end Erdos287.PairPrimeMoment
