import Erdos287.ClassicalDI.SharedShort.FirstCauchy
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.RootFamily
import Erdos287.RootDistributionReduction.GammaDispersion.Nonzero

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset MeasureTheory PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPairCarrierTermFrequency_summable (mode : Bool × Bool) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mode P hN f rPhi r hM w L R V β) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  exact (productWindowPairTermFrequency_summable mode rPhi r hM w L R w L R
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) V V β β).mul_left _

theorem actualPairCarrierUnitFrequency_four_terms (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierUnitFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r hM w L R V β h =
      Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (true, true) P hN f rPhi r hM w L R V β h -
      Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (true, false) P hN f rPhi r hM w L R V β h -
      Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (false, true) P hN f rPhi r hM w L R V β h +
      Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (false, false) P hN f rPhi r hM w L R V β h := by
  unfold actualPairCarrierUnitFrequency Native.actualPairCarrierTermFrequency
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  rw [productWindowUnitPairFrequency_four_terms rPhi r hM w L R w L R
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
    (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)]
  ring

variable {Aux : Finset ℕ} {s : ℕ}

def actualSharedPairTermNonzero (mode : Bool × Bool) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else Native.actualPairCarrierTermFrequency
    (A := A) (e := e) (S := Aux) (T := T) (short := s) mode P hN f rPhi r hM w L R V β h


def actualSharedNonSquareMass (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℝ :=
  ‖∑' h : ℤ, if h = 0 then 0 else Native.actualPairCarrierTermFrequency
    (A := A) (e := e) (S := Aux) (T := T) (short := s) (true, false) P hN f rPhi r hM w L R V β h‖ +
  ‖∑' h : ℤ, if h = 0 then 0 else Native.actualPairCarrierTermFrequency
    (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, true) P hN f rPhi r hM w L R V β h‖ +
  ‖∑' h : ℤ, if h = 0 then 0 else Native.actualPairCarrierTermFrequency
    (A := A) (e := e) (S := Aux) (T := T) (short := s) (false, false) P hN f rPhi r hM w L R V β h‖


theorem actualPairCarrierUnitNonzero_four_terms (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    (∑' h : ℤ, if h = 0 then 0 else actualPairCarrierUnitFrequency
      (A := A) (e := e) (S := Aux) (T := T) (short := s) P hN f rPhi r hM w L R V β h) =
      actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        (true, true) P hN f rPhi r hM w L R V β -
      actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        (true, false) P hN f rPhi r hM w L R V β -
      actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        (false, true) P hN f rPhi r hM w L R V β +
      actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        (false, false) P hN f rPhi r hM w L R V β := by
  apply nonzero_four_tsum _ _ _ _ _
    (actualPairCarrierTermFrequency_summable (true, true) P hN f rPhi r hM w L R V β)
    (actualPairCarrierTermFrequency_summable (true, false) P hN f rPhi r hM w L R V β)
    (actualPairCarrierTermFrequency_summable (false, true) P hN f rPhi r hM w L R V β)
    (actualPairCarrierTermFrequency_summable (false, false) P hN f rPhi r hM w L R V β)
  exact fun h => actualPairCarrierUnitFrequency_four_terms P hN f rPhi r hM w L R V β h

theorem actualPairCarrierTT_eq_family (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    Native.actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := T) (short := s)
      (true, true) P hN f rPhi r hM w L R V β h =
    typeIISharedPairProductFrequencyFamily Dispersion.actualDensityModulus Dispersion.actualDensityResidue
      (actualPairCarrierRootWeight (A := A) (e := e) (Aux := Aux) (WF := T) (short := s) P hN f)
      V β (fun _ _ _ _ => True) rPhi r hM w L R h := by
  unfold Native.actualPairCarrierTermFrequency productWindowPairTermFrequency typeIISharedPairProductFrequencyFamily
  simp only [ite_true, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
