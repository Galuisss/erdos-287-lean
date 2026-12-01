import Erdos287.ClassicalDI.Dispersion.SharedSource
import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.Family

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset SieveModel PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}

def actualPairCarrierRootWeight (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : Dispersion.ActualDensityRoot A e N Aux WF short) : ℂ :=
  if (i.1.val.2 * short, i.1.val.1) ∈ P then Dispersion.actualDensityWeight hN f i else 0

theorem actualPairCarrierRootWeight_norm_le (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : Dispersion.ActualDensityRoot A e N Aux WF short) :
    ‖actualPairCarrierRootWeight P hN f i‖ ≤ ‖Dispersion.actualDensityWeight hN f i‖ := by
  unfold actualPairCarrierRootWeight
  split_ifs
  · exact le_rfl
  · exact (norm_zero.trans_le (norm_nonneg _))

def actualRetainedMask
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (Y W : ℝ) (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ) : Prop :=
  mask s i z m n ∧ typeIISharedTTRetainedMask Y W i.1.val z.1.val m n

def actualRegionMask
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (Y W : ℝ) (stage : SharedTTRegion) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ) : Prop :=
  mask s i z m n ∧ typeIISharedTTRegion Y W i.1.val z.1.val m n = stage

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
  (f : ℕ → ArithmeticFunction ℂ) (Aux WF Q V : Finset ℕ) (β : ℕ → ℂ)
  (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s → Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)

theorem actualFamily_retained_split
    (Y W : ℝ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (mask s) rPhi r hM w L R) =
      (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRetainedMask mask Y W s i z m n) rPhi r hM w L R) +
      ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained, ∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRegionMask mask Y W stage s i z m n) rPhi r hM w L R := by
  calc
    _ = ∑ s ∈ Q, (typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRetainedMask mask Y W s i z m n) rPhi r hM w L R +
        ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRegionMask mask Y W stage s i z m n) rPhi r hM w L R) := by
      apply sum_congr rfl
      intro s hs
      dsimp only [actualRetainedMask, actualRegionMask]
      exact
        typeIIShared_nonzero_family_retained_split Dispersion.actualDensityModulus Dispersion.actualDensityResidue
          (actualPairCarrierRootWeight P hN (f s)) V β (mask s) (fun i ↦ i.1.val) Y W rPhi r hM w L R
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      exact sum_comm

theorem actualFamily_retained_error
    (Y W : ℝ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖(∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (mask s) rPhi r hM w L R) - (∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRetainedMask mask Y W s i z m n) rPhi r hM w L R)‖ ≤
      ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained, ‖∑ s ∈ Q, typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β
        (fun i z m n ↦ actualRegionMask mask Y W stage s i z m n) rPhi r hM w L R‖ := by
  rw [actualFamily_retained_split A e N hN P f Aux WF Q V β mask Y W,
    add_sub_cancel_left]
  exact norm_sum_le _ _



end
end Erdos287.ClassicalDI.SharedShort
