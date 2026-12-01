import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson
import Erdos287.RootDistributionReduction.GammaDispersion.Frequencies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots actualDensityModulus actualDensityResidue actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedBadAuxTTFrequency (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (G : ℝ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    if G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ) then
      actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
        productWindowPairTermFrequency (true, true) rPhi r hM w L R w L R
          (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
            V V β β h else 0

theorem actualSharedBadAuxTTFrequency_eq_family (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (G : ℝ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualSharedBadAuxTTFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f G rPhi r hM w L R V β h =
      typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
        (actualPairCarrierRootWeight P hN f) V β
        (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) rPhi r hM w L R h := by
  unfold actualSharedBadAuxTTFrequency typeIISharedPairProductFrequencyFamily
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hg : G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)
  · simp only [hg, ite_true, productWindowPairTermFrequency, mul_sum]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  · simp only [hg, ite_false, sum_const_zero]

theorem actualSharedBadAuxTTNonzero_count (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (G : ℝ)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (U : ℕ)
    (hU : ∀ i z : ActualDensityRoot A e N S T short,
      Nat.lcm (actualDensityModulus i) (actualDensityModulus z) ≤ U) :
    ‖∑' h : ℤ, if h = 0 then 0 else actualSharedBadAuxTTFrequency
      (A := A) (e := e) (S := S) (T := T) (short := short) P hN f G rPhi r hM w L R V β h‖ ≤
      typeIISharedPairCountFamily (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
        (actualPairCarrierRootWeight P hN f) V β
        (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) ⌈5 * M⌉₊ +
      (10 * M / (U : ℝ)) * typeIISharedPairCountFamily (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
        (actualPairCarrierRootWeight P hN f) V β
        (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) U := by
  have he := typeIIShared_pairProduct_nonzero_family_poisson (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN f) V β
    (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) rPhi r hM w L R
  have hh : (∑' h : ℤ, if h = 0 then 0 else actualSharedBadAuxTTFrequency
      (A := A) (e := e) (S := S) (T := T) (short := short) P hN f G rPhi r hM w L R V β h) =
      typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
        (actualPairCarrierRootWeight P hN f) V β
        (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) rPhi r hM w L R := by
    rw [he]
    apply tsum_congr
    intro h
    by_cases hz : h = 0
    · simp only [hz, ite_true]
    · simp only [hz, ite_false, actualSharedBadAuxTTFrequency_eq_family]
  rw [hh]
  exact typeIIShared_pairProduct_nonzero_family_count (ι := ActualDensityRoot A e N S T short) actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN f) V β
    (fun i z _ _ => G < (Nat.gcd i.1.val.1 z.1.val.1 : ℝ)) rPhi r hM hw L R U
      actualDensityResidue_coprime hU

end
end Erdos287.PairPrimeMoment
