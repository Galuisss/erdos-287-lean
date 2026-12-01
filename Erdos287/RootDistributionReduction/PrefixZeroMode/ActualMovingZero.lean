import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualMovingCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

/-- The genuine physical h=0 term with all original signed lambda/WF/root labels. -/
def actualProductWindowUnitZero (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
    actualDensityWeight hN f i * star (actualDensityWeight hN f j) *
      (M / (Nat.lcm (actualDensityModulus i) (actualDensityModulus j) : ℝ) : ℂ) *
        ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * movingUnitRatioError r w L R w L R (M * x)
          (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j)
          (actualDensityResidue_coprime i) (actualDensityResidue_coprime j) V V β β

theorem actualProductWindowUnitFrequency_zero (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    actualProductWindowUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r hM w L R V β 0 =
      actualProductWindowUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f rPhi r M w L R V β := by
  unfold actualProductWindowUnitFrequency actualProductWindowUnitZero
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [productWindowUnitPairFrequency_zero_normalized rPhi r hM w L R w L R
    (actualDensityModulus i) (actualDensityModulus j) (actualDensityResidue i) (actualDensityResidue j)
    (actualDensityResidue_coprime i) (actualDensityResidue_coprime j)]
  ring

attribute [local irreducible] actualProductWindowUnitZero actualProductWindowUnitFrequency

/-- Complete original moving-window square: its actual physical ratio term and all nonzero h. -/
theorem actualProductWindowUnitCutoff_zero_nonzero (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualProductWindowUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r Y M w L R V β =
      actualProductWindowUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f rPhi r M w L R V β +
      ∑' h : ℤ, if h = 0 then 0 else
        actualProductWindowUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
          hN f rPhi r hM w L R V β h := by
  have hs := actualProductWindowUnitFrequency_summable (A := A) (e := e) (S := S) (T := T) (short := short)
    hN f rPhi r hM w L R V β
  rw [actualProductWindowUnitCutoff_poisson hN f rPhi r Y hM hY,
    hs.tsum_eq_add_tsum_ite 0, actualProductWindowUnitFrequency_zero hN f rPhi r hM]

end

end Erdos287.PairPrimeMoment
