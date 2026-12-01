import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Budget
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres
import Erdos287.DITail.Coefficients

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem sharedShort_joint_poisson_zero_M26 {N D C V₀ W₀ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 0 ≤ D) (hC : 0 < C)
    (hV₀ : 1 ≤ V₀) (hW₀ : 1 ≤ W₀) (hVN : 4 * V₀ ≤ N ^ (3 : ℕ)) (hWN : W₀ ≤ N ^ (3 : ℕ))
    (Us Vs Cs : Finset ℕ+) (Ws : Finset ℤ)
    (hVs : ∀ v ∈ Vs, V₀ ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V₀)
    (hzero : ∀ w ∈ Ws, w ≠ 0) (hWs : ∀ w ∈ Ws, (w.natAbs : ℝ) ≤ W₀)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C Us Vs Ws Cs B 0‖ ^ 2 ≤
      N ^ DITail.omega * (Us.card : ℝ) * D ^ 2 * W₀ * DITail.coefficientMass Us Vs Ws B := by
  have he : DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C Us Vs Ws Cs B 0 =
      ∑ u ∈ Us, DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C {u} Vs Ws Cs (fun _ v w ↦ B u v w) 0 := by
    simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product, sum_singleton]
  have hE : 0 ≤ DITail.coefficientMass Us Vs Ws B :=
    sum_nonneg fun u hu ↦ sum_nonneg fun v hv ↦ sum_nonneg fun w hw ↦ sq_nonneg _
  rw [he]
  calc
    _ ≤ (Us.card : ℝ) * ∑ u ∈ Us,
        ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C {u} Vs Ws Cs (fun _ v w ↦ B u v w) 0‖ ^ 2 := norm_sum_sq_le_card_energy _ _
    _ ≤ (Us.card : ℝ) * ∑ u ∈ Us,
        (80000 * D ^ 2 * W₀ * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3) *
          ∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro u hu
      exact secondZero_block_norm_sq_le _ hD hC hV₀ hW₀ u Vs Ws Cs hVs hzero hWs (B u)
    _ = ((Us.card : ℝ) * D ^ 2 * W₀ * DITail.coefficientMass Us Vs Ws B) *
        (80000 * (1 + Real.log W₀) ^ 3 * (1 + Real.log (4 * V₀)) ^ 3) := by
      rw [← mul_sum]
      unfold DITail.coefficientMass
      ring
    _ ≤ ((Us.card : ℝ) * D ^ 2 * W₀ * DITail.coefficientMass Us Vs Ws B) * N ^ DITail.omega :=
      mul_le_mul_of_nonneg_left (secondZero_polylog_M26 hN hV₀ hW₀ hVN hWN) (by positivity)
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
