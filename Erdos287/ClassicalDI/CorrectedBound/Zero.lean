import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Scalar
import Erdos287.DITail.Coefficients
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FiniteCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment
open scoped SchwartzMap FourierTransform

/-- The corrected zero mode for the actual signed coefficient, with closed windows allowed. -/
theorem signed_zero_norm_sq_le (r : ℕ) {D C U V W : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (Us Vs Cs : Finset ℕ+) (Ws : Finset ℤ)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V)
    (hzero : ∀ w ∈ Ws, w ≠ 0)
    (hWs : ∀ w ∈ Ws, (w.natAbs : ℝ) ≤ W)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws Cs B 0‖ ^ 2 ≤
      160000 * D ^ 2 * U * W * (1 + Real.log W) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * DITail.coefficientMass Us Vs Ws B := by
  let A := 80000 * D ^ 2 * W * (1 + Real.log W) ^ 3 *
    (1 + Real.log (4 * V)) ^ 3
  have hA : 0 ≤ A := by
    have hwlog := Real.log_nonneg hW
    have hvlog := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    dsimp only [A]
    positivity
  let F := fun u : ℕ+ =>
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} Vs Ws Cs (fun _ v w => B u v w) 0
  have hper (u : ℕ+) : ‖F u‖ ^ 2 ≤
      A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
    secondZero_block_norm_sq_le r hD hC hV hW u Vs Ws Cs hVs hzero hWs (B u)
  have he : DIPoisson.blockFrequency (DICutoff.schwartzPhi r)
      (DICutoff.schwartzPhi r) D C Us Vs Ws Cs B 0 = ∑ u ∈ Us, F u := by
    simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product,
      sum_singleton, F]
  have hcard : (Us.card : ℝ) ≤ 2 * U :=
    DIZeroFrequency.card_pnat_le Us (by linarith) hUs
  have hsum : (∑ u ∈ Us, ‖F u‖ ^ 2) ≤
      ∑ u ∈ Us, A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
    sum_le_sum fun u _ => hper u
  rw [he]
  calc
    _ ≤ (Us.card : ℝ) * ∑ u ∈ Us, ‖F u‖ ^ 2 := norm_sum_sq_le_card_energy Us F
    _ ≤ (2 * U) * ∑ u ∈ Us,
        A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
      mul_le_mul hcard hsum
        (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    _ = _ := by
      rw [← mul_sum]
      unfold DITail.coefficientMass
      dsimp only [A]
      ring

end

end Erdos287.ClassicalDI.CorrectedBound
