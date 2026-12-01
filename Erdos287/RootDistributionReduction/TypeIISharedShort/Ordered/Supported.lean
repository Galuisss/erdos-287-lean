import Erdos287.RootDistributionReduction.TypeIISharedShort.Ordered.Actual
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  actualDensityModulus actualDensityResidue actualPairCarrierRootWeight

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
  (f : ℕ → ArithmeticFunction ℂ) (Aux WF Q V : Finset ℕ) (β : ℕ → ℂ)
  (mask : ∀ s, ActualDensityRoot A e N Aux WF s → ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)

theorem actualShared_nonzero_family_ordered_of_off
    (hsym : ∀ s ∈ Q, ∀ i z m n, mask s z i n m ↔ mask s i z m n)
    (hoff : ∀ s ∈ Q, ∀ i z m n, mask s i z m n → m ≠ n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
      (mask s) rPhi r hM w L R) =
    (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
      (fun i z m n ↦ mask s i z m n ∧ n < m) rPhi r hM w L R) +
    star (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
      (fun i z m n ↦ mask s i z m n ∧ n < m) rPhi r hM w L R) := by
  calc
    _ = ∑ s ∈ Q,
        (typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
          actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
          (fun i z m n ↦ mask s i z m n ∧ n < m) rPhi r hM w L R +
        star (typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
          actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
          (fun i z m n ↦ mask s i z m n ∧ n < m) rPhi r hM w L R)) := by
      apply sum_congr rfl
      intro s hs
      exact typeIIShared_nonzero_family_ordered_of_off actualDensityModulus actualDensityResidue
        (actualPairCarrierRootWeight P hN (f s)) V β (mask s) (hsym s hs) (hoff s hs) rPhi r hM w L R
    _ = _ := by rw [sum_add_distrib, star_sum]

theorem actualShared_nonzero_family_ordered_norm_of_off
    (hsym : ∀ s ∈ Q, ∀ i z m n, mask s z i n m ↔ mask s i z m n)
    (hoff : ∀ s ∈ Q, ∀ i z m n, mask s i z m n → m ≠ n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
      (mask s) rPhi r hM w L R‖ ≤
    2 * ‖∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
      (fun i z m n ↦ mask s i z m n ∧ n < m) rPhi r hM w L R‖ := by
  rw [actualShared_nonzero_family_ordered_of_off A e N hN P f Aux WF Q V β mask hsym hoff]
  apply (norm_add_le _ _).trans
  rw [norm_star]
  nlinarith

end
end Erdos287.PairPrimeMoment
