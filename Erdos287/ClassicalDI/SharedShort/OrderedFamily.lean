import Erdos287.ClassicalDI.SharedShort.RootFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.Ordered.Supported

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
  (f : ℕ → ArithmeticFunction ℂ) (Aux WF Q V : Finset ℕ) (beta : ℕ → ℂ)
  (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
    Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)

/-- Ordering the off-diagonal preserves the entire original root sum. -/
theorem actualRootFamily_ordered_of_off
    (hsym : ∀ s ∈ Q, ∀ i z m k, mask s z i k m ↔ mask s i z m k)
    (hoff : ∀ s ∈ Q, ∀ i z m k, mask s i z m k → m ≠ k)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily P hN f Q V beta mask rPhi r hM w L R =
      actualRootFamily P hN f Q V beta (fun s i z m k => mask s i z m k ∧ k < m) rPhi r hM w L R +
        star (actualRootFamily P hN f Q V beta (fun s i z m k => mask s i z m k ∧ k < m) rPhi r hM w L R) := by
  unfold actualRootFamily
  rw [star_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  exact typeIIShared_nonzero_family_ordered_of_off Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (actualPairCarrierRootWeight P hN (f s)) V beta (mask s) (hsym s hs) (hoff s hs) rPhi r hM w L R

theorem actualRootFamily_ordered_norm
    (hsym : ∀ s ∈ Q, ∀ i z m k, mask s z i k m ↔ mask s i z m k)
    (hoff : ∀ s ∈ Q, ∀ i z m k, mask s i z m k → m ≠ k)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖actualRootFamily P hN f Q V beta mask rPhi r hM w L R‖ ≤
      2 * ‖actualRootFamily P hN f Q V beta
        (fun s i z m k => mask s i z m k ∧ k < m) rPhi r hM w L R‖ := by
  rw [actualRootFamily_ordered_of_off A e N hN P f Aux WF Q V beta mask hsym hoff]
  exact (norm_add_le _ _).trans_eq (by rw [norm_star]; ring)

theorem actualRootFamily_retained_ordered_norm
    (Y W : ℝ) (hsym : ∀ s ∈ Q, ∀ i z m k, mask s z i k m ↔ mask s i z m k)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖actualRootFamily P hN f Q V beta (actualRetainedMask mask Y W) rPhi r hM w L R‖ ≤
      2 * ‖actualRootFamily P hN f Q V beta
        (fun s i z m k => actualRetainedMask mask Y W s i z m k ∧ k < m) rPhi r hM w L R‖ := by
  apply actualRootFamily_ordered_norm A e N hN P f Aux WF Q V beta (actualRetainedMask mask Y W)
  · intro s hs i z m k
    unfold actualRetainedMask
    rw [hsym s hs i z m k, typeIISharedTTRetainedMask_swap]
  · intro s hs i z m k h
    exact h.2.2.1

end
end Erdos287.ClassicalDI.SharedShort
