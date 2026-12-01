import Erdos287.RootDistributionReduction.PrefixZeroMode.CanonicalUnitPhase
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityWFModulus (i : ActualDensityRoot A e N S T short) : ℕ := i.1.val.2 * short

theorem actualDensityWFModulus_dvd (i : ActualDensityRoot A e N S T short) :
    actualDensityWFModulus i ∣ actualDensityModulus i := by
  unfold actualDensityWFModulus actualDensityModulus
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem actualDensityResidue_common_wf_class (i j : ActualDensityRoot A e N S T short) :
    actualDensityResidue i ≡ actualDensityResidue j
      [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] := by
  have hi := actualDensityLabel_good i.1
  have hj := actualDensityLabel_good j.1
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  letI : NeZero (j.1.val.2 * short) := ⟨hj.2.2.2.1.ne'⟩
  exact canonicalPrimeResidue_common_wf_class A (preSieveCutoff sieveDimension) e
    i.1.val.1 j.1.val.1 (i.1.val.2 * short) (j.1.val.2 * short) i.2.val j.2.val
    (Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j))
    hi.2.1 hj.2.1 hi.2.2.2.2.1 hj.2.2.2.2.1 hi.2.2.2.2.2 hj.2.2.2.2.2
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem actualDensityWF_gcd_dvd (i j : ActualDensityRoot A e N S T short) :
    Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j) ∣
      Nat.gcd (actualDensityModulus i) (actualDensityModulus j) :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (actualDensityWFModulus_dvd i))
    ((Nat.gcd_dvd_right _ _).trans (actualDensityWFModulus_dvd j))

/-- The actual root ratio congruence retains the plain common-WF short congruence. -/
theorem actualRootRatioClass_implies_wf_modEq (i j : ActualDensityRoot A e N S T short)
    (m n : ℕ)
    (hclass : (m : ZMod (Nat.gcd (actualDensityModulus i) (actualDensityModulus j))) =
      (rootRatioClass (Nat.gcd (actualDensityModulus i) (actualDensityModulus j))
        (actualDensityResidue i) (actualDensityResidue j)
        ((actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
        ((actualDensityResidue_coprime j).of_dvd_right (Nat.gcd_dvd_right _ _)) :
          ZMod (Nat.gcd (actualDensityModulus i) (actualDensityModulus j))) * n) :
    m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] :=
  rootRatioClass_implies_common_short_class _ _ _ _ m n
    ((actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
    ((actualDensityResidue_coprime j).of_dvd_right (Nat.gcd_dvd_right _ _))
    (actualDensityWF_gcd_dvd i j) (actualDensityResidue_common_wf_class i j) hclass

theorem actualInverseCompatibility_implies_wf_modEq (i j : ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus j))
    (hcompat : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus j) (actualDensityResidue j) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus j)]) :
    m ≡ n [MOD Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus j)] := by
  exact cross_class_implies_common_short_class _ _ _ _ m n (actualDensityWF_gcd_dvd i j)
    ((actualDensityResidue_coprime i).of_dvd_right
      ((Nat.gcd_dvd_left _ _).trans (actualDensityWFModulus_dvd i)))
    (actualDensityResidue_common_wf_class i j)
    ((inverse_compatibility_iff_cross _ _ _ _ m n
      (actualDensityResidue_coprime i) (actualDensityResidue_coprime j) hm hn).mp hcompat)

end

end Erdos287.PairPrimeMoment
