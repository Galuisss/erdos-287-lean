import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualMovingRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

theorem finite_complex_row_square {ι : Type*} [Fintype ι] (U : Finset ℕ)
    (φ : ℕ → ℂ) (C : ι → ℂ) (X : ι → ℕ → ℂ) :
    (∑ u ∈ U, φ u * ((∑ i, C i * X i u) * star (∑ j, C j * X j u))) =
      ∑ i, ∑ j, C i * star (C j) * ∑ u ∈ U, φ u * (X i u * star (X j u)) := by
  simp only [star_sum, star_mul, mul_sum, sum_mul]
  conv_lhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro u hu
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

/-- The original complete lambda/WF row with its physical product window. -/
def actualProductWindowUnitCutoff (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 Y, (DICutoff.phi rPhi ((u : ℝ) / M) : ℂ) *
    (actualAuxUnitShortRow A e N hN f S T V (smoothProductWindowCoefficient r w L R u β) short u *
      star (actualAuxUnitShortRow A e N hN f S T V (smoothProductWindowCoefficient r w L R u β) short u))

theorem actualProductWindowUnitCutoff_eq_pairs (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualProductWindowUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r Y M w L R V β =
      ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
        actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
          productWindowUnitPairCount rPhi r Y M w L R w L R
            (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j) V V β β := by
  unfold actualProductWindowUnitCutoff
  simp_rw [actualAuxUnitShortRow_eq_densityRoots hN f]
  rw [finite_complex_row_square]
  rfl

def actualProductWindowUnitFrequency (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
    actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j) V V β β h

theorem actualProductWindowUnitFrequency_summable (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (actualProductWindowUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r hM w L R V β) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro j hj
  exact (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j)
    (actualDensityResidue_coprime i) (actualDensityResidue_coprime j) V V β β).mul_left _

attribute [local irreducible] actualDensityWeight actualDensityModulus actualDensityResidue

theorem actualProductWindowUnitCutoff_poisson (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualProductWindowUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r Y M w L R V β =
      ∑' h : ℤ, actualProductWindowUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f rPhi r hM w L R V β h := by
  let F := fun (i j : ActualDensityRoot A e N S T short) (h : ℤ) ↦
    actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j) V V β β h
  have hs (i j : ActualDensityRoot A e N S T short) : Summable (F i j) :=
    (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
      (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j)
      (actualDensityResidue_coprime i) (actualDensityResidue_coprime j) V V β β).mul_left _
  calc
    _ = ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
        ∑' h : ℤ, F i j h := by
      rw [actualProductWindowUnitCutoff_eq_pairs]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [productWindowUnitPairCount_poisson rPhi r Y hM hY w L R w L R
        (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j)
        (actualDensityResidue_coprime i) (actualDensityResidue_coprime j)]
      dsimp only [F]
      rw [tsum_mul_left]
    _ = ∑ i : ActualDensityRoot A e N S T short, ∑' h : ℤ,
        ∑ j : ActualDensityRoot A e N S T short, F i j h := by
      apply sum_congr rfl
      intro i hi
      exact (Summable.tsum_finsetSum (fun j hj ↦ hs i j)).symm
    _ = _ := (Summable.tsum_finsetSum (fun i hi ↦ summable_sum (fun j hj ↦ hs i j))).symm

end

end Erdos287.PairPrimeMoment
