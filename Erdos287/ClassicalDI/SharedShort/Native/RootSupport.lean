import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.RootDistributionReduction.GammaDispersion.Frequencies
import Erdos287.RootDistributionReduction.PrefixZeroMode.CanonicalUnitPhase
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment

attribute [local irreducible] sieveDimension M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityWFModulus (i : Dispersion.ActualDensityRoot A e N S T short) : ℕ := i.1.val.2 * short

theorem actualDensityWFModulus_dvd (i : Dispersion.ActualDensityRoot A e N S T short) :
    actualDensityWFModulus i ∣ Dispersion.actualDensityModulus i := by
  unfold actualDensityWFModulus Dispersion.actualDensityModulus
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem actualDensityResidue_common_wf_class (i j : Dispersion.ActualDensityRoot A e N S T short) :
    Dispersion.actualDensityResidue i ≡ Dispersion.actualDensityResidue j
      [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] := by
  have hi := Dispersion.actualDensityLabel_good i.1
  have hj := Dispersion.actualDensityLabel_good j.1
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  letI : NeZero (j.1.val.2 * short) := ⟨hj.2.2.2.1.ne'⟩
  exact canonicalPrimeResidue_common_wf_class A (SieveModel.preCutoff) e
    i.1.val.1 j.1.val.1 (i.1.val.2 * short) (j.1.val.2 * short) i.2.val j.2.val
    (Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j))
    hi.2.1 hj.2.1 hi.2.2.2.2.1 hj.2.2.2.2.1 hi.2.2.2.2.2 hj.2.2.2.2.2
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem actualDensityWF_gcd_dvd (i j : Dispersion.ActualDensityRoot A e N S T short) :
    Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j) ∣
      Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus j) :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (actualDensityWFModulus_dvd i))
    ((Nat.gcd_dvd_right _ _).trans (actualDensityWFModulus_dvd j))

/-- The actual root ratio congruence retains the plain common-WF short congruence. -/
theorem actualRootRatioClass_implies_wf_modEq (i j : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ)
    (hclass : (m : ZMod (Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus j))) =
      (rootRatioClass (Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus j))
        (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue j)
        ((Dispersion.actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
        ((Dispersion.actualDensityResidue_coprime j).of_dvd_right (Nat.gcd_dvd_right _ _)) :
          ZMod (Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus j))) * n) :
    m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] :=
  rootRatioClass_implies_common_short_class _ _ _ _ m n
    ((Dispersion.actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
    ((Dispersion.actualDensityResidue_coprime j).of_dvd_right (Nat.gcd_dvd_right _ _))
    (actualDensityWF_gcd_dvd i j) (actualDensityResidue_common_wf_class i j) hclass

theorem actualInverseCompatibility_implies_wf_modEq (i j : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus j))
    (hcompat : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus j) (Dispersion.actualDensityResidue j) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus j)]) :
    m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] := by
  exact cross_class_implies_common_short_class _ _ _ _ m n (actualDensityWF_gcd_dvd i j)
    ((Dispersion.actualDensityResidue_coprime i).of_dvd_right
      ((Nat.gcd_dvd_left _ _).trans (actualDensityWFModulus_dvd i)))
    (actualDensityResidue_common_wf_class i j)
    ((inverse_compatibility_iff_cross _ _ _ _ m n
      (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime j) hm hn).mp hcompat)

def actualPairCarrierTermFrequency (mode : Bool × Bool) (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      productWindowPairTermFrequency mode rPhi r hM w L R w L R
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) V V β β h

end

end Erdos287.ClassicalDI.SharedShort.Native
