import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.RootDistributionReduction.PrefixZeroMode.CarrierFirstCauchy

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset MeasureTheory PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualPairCarrierUnitShortRow (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short,
    actualPairCarrierRootWeight P hN f i *
      unitShortColumn V β (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) u

theorem actualPairCarrierUnitShortRow_eq_densityRoots (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short) P hN f V β u =
      ∑ i : Dispersion.ActualDensityRoot A e N S T short,
        actualPairCarrierRootWeight P hN f i * unitShortColumn V β (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) u := rfl

def actualPairCarrierUnitCutoff (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 Y, (DICutoff.phi rPhi ((u : ℝ) / M) : ℂ) *
    (actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f V (smoothProductWindowCoefficient r w L R u β) u *
      star (actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f V (smoothProductWindowCoefficient r w L R u β) u))

theorem actualPairCarrierUnitCutoff_eq_pairs (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β =
      ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
        actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
          productWindowUnitPairCount rPhi r Y M w L R w L R
            (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) V V β β := by
  unfold actualPairCarrierUnitCutoff
  simp_rw [actualPairCarrierUnitShortRow_eq_densityRoots P hN f]
  rw [finite_complex_row_square]
  rfl



def actualWeightedProductWindowUnitZero (C : Dispersion.ActualDensityRoot A e N S T short → ℂ)
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
    C i * star (C z) * (M / (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) : ℂ) *
      ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * movingUnitRatioError r w L R w L R (M * x)
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
        (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z) V V β β

def actualPairCarrierUnitZero (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualWeightedProductWindowUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
    (actualPairCarrierRootWeight P hN f) rPhi r M w L R V β


def actualPairCarrierUnitFrequency (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) V V β β h

theorem actualPairCarrierUnitFrequency_summable (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r hM w L R V β) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  exact (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
    (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z) V V β β).mul_left _

theorem actualPairCarrierUnitCutoff_poisson (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ))
    (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β =
      ∑' h : ℤ, actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f rPhi r hM w L R V β h := by
  let F := fun (i z : Dispersion.ActualDensityRoot A e N S T short) (h : ℤ) ↦
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      productWindowUnitPairFrequency rPhi r hM w L R w L R
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) V V β β h
  have hs (i z : Dispersion.ActualDensityRoot A e N S T short) : Summable (F i z) :=
    (productWindowUnitPairFrequency_summable rPhi r hM w L R w L R
      (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
      (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z) V V β β).mul_left _
  calc
    _ = ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
        ∑' h : ℤ, F i z h := by
      rw [actualPairCarrierUnitCutoff_eq_pairs P hN f]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      rw [productWindowUnitPairCount_poisson rPhi r Y hM hY w L R w L R
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
        (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)]
      dsimp only [F]
      rw [tsum_mul_left]
    _ = ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑' h : ℤ,
        ∑ z : Dispersion.ActualDensityRoot A e N S T short, F i z h := by
      apply sum_congr rfl
      intro i hi
      exact (Summable.tsum_finsetSum (fun z hz ↦ hs i z)).symm
    _ = _ := (Summable.tsum_finsetSum (fun i hi ↦ summable_sum (fun z hz ↦ hs i z))).symm

theorem actualPairCarrierUnitFrequency_zero (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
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
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
    (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)]
  ring

theorem actualPairCarrierUnitCutoff_zero_nonzero (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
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



theorem actualPairCarrierUnitCutoff_re (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    (actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β).re =
      ∑ u ∈ Icc 0 Y, DICutoff.phi rPhi ((u : ℝ) / M) *
        ‖actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) := by
  unfold actualPairCarrierUnitCutoff
  simp only [← complex_norm_sq, ← Complex.ofReal_mul, ← complex_finset_sum, Complex.ofReal_re]

theorem actualPairCarrierUnitRow_first_cauchy (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ)) (w L R : ℝ)
    (V U : Finset ℕ) (β α : ℕ → ℂ)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖∑ u ∈ U, α u * actualPairCarrierUnitShortRow
      (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) ≤
      (∑ u ∈ U, ‖α u‖ ^ (2 : ℕ)) *
        (actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f DICutoff.order r Y M w L R V β).re := by
  have hsub : U ⊆ Icc 0 Y := by
    intro u hu
    have huM := (div_le_iff₀ hM).mp (hU u hu).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast (show (u : ℝ) ≤ Y by linarith only [huM, hY, hM])⟩
  apply (finite_column_cauchy U α _).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [actualPairCarrierUnitCutoff_re]
  calc
    _ = ∑ u ∈ U, DICutoff.phi DICutoff.order ((u : ℝ) / M) *
        ‖actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) := by
      apply sum_congr rfl
      intro u hu
      rw [DICutoff.phi_eq_one (hU u hu), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun u hu _ ↦ mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))



end
end Erdos287.ClassicalDI.SharedShort
