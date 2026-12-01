import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualPairCarrierUnitFrequency (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) V V β β h

theorem actualPairCarrierUnitFrequency_summable (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r hM w L R V β) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  exact (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
    (actualDensityResidue_coprime i) (actualDensityResidue_coprime z) V V β β).mul_left _

theorem actualPairCarrierUnitCutoff_poisson (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β =
      ∑' h : ℤ, actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f rPhi r hM w L R V β h := by
  let F := fun (i z : ActualDensityRoot A e N S T short) (h : ℤ) ↦
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) V V β β h
  have hs (i z : ActualDensityRoot A e N S T short) : Summable (F i z) :=
    (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
      (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
      (actualDensityResidue_coprime i) (actualDensityResidue_coprime z) V V β β).mul_left _
  calc
    _ = ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
        ∑' h : ℤ, F i z h := by
      rw [actualPairCarrierUnitCutoff_eq_pairs P hN f]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      rw [productWindowUnitPairCount_poisson rPhi r Y hM hY w L R w L R
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
        (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)]
      dsimp only [F]
      rw [tsum_mul_left]
    _ = ∑ i : ActualDensityRoot A e N S T short, ∑' h : ℤ,
        ∑ z : ActualDensityRoot A e N S T short, F i z h := by
      apply sum_congr rfl
      intro i hi
      exact (Summable.tsum_finsetSum (fun z hz ↦ hs i z)).symm
    _ = _ := (Summable.tsum_finsetSum (fun i hi ↦ summable_sum (fun z hz ↦ hs i z))).symm

theorem actualPairCarrierUnitFrequency_zero (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r hM w L R V β 0 =
      actualPairCarrierUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f rPhi r M w L R V β := by
  unfold actualPairCarrierUnitFrequency actualPairCarrierUnitZero actualWeightedProductWindowUnitZero
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  rw [productWindowUnitPairFrequency_zero_normalized rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
    (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)]
  ring

theorem actualPairCarrierUnitCutoff_zero_nonzero (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β =
      actualPairCarrierUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f rPhi r M w L R V β +
      ∑' h : ℤ, if h = 0 then 0 else
        actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f rPhi r hM w L R V β h := by
  have hs := actualPairCarrierUnitFrequency_summable (A := A) (e := e) (S := S) (T := T) (short := short)
    P hN f rPhi r hM w L R V β
  rw [actualPairCarrierUnitCutoff_poisson P hN f rPhi r Y hM hY,
    hs.tsum_eq_add_tsum_ite 0, actualPairCarrierUnitFrequency_zero P hN f rPhi r hM]

end

end Erdos287.PairPrimeMoment
