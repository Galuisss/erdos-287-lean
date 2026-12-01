import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualPairCarrierRootWeight actualDensityWeight actualSharedCommonExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedCommonDifferenceQuotient_spec (i z : ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) :
    ((m / Nat.gcd m n : ℕ) : ℤ) - (n / Nat.gcd m n : ℕ) =
      (s : ℤ) * sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n) := by
  let d := Nat.gcd m n
  have he := actualInverseCompatibility_implies_wf_modEq i z m n hm hn hc
  have hs := Nat.dvd_gcd (dvd_mul_left s i.1.val.2) (dvd_mul_left s z.1.val.2)
  have hds : d.Coprime s := (hm.of_dvd_left (Nat.gcd_dvd_left m n)).of_dvd_right
    ((dvd_mul_left s i.1.val.2).trans (actualDensityWFModulus_dvd i))
  have hmul : d * (m / d) ≡ d * (n / d) [MOD s] := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
    exact he.of_dvd hs
  have hr := Nat.ModEq.cancel_left_of_coprime hds.symm.gcd_eq_one hmul
  have hh := Nat.modEq_iff_dvd.mp hr.symm
  simpa only [sharedShortDifferenceQuotient, mul_comm] using (Int.ediv_mul_cancel hh).symm

def actualSharedCommonGatedPhase (i z : ActualDensityRoot A e N Aux WF s) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z) then
      if longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
        longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
          [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)] then
        actualSharedCommonExpression i z m n hm
          (sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
      else 0
    else 0
  else 0

theorem actualSharedWeightedPhase_eq_common (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N Aux WF s, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime s)
    (i z : ActualDensityRoot A e N Aux WF s) (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
        (actualDensityResidue i) (actualDensityResidue z) m n h =
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      actualSharedCommonGatedPhase i z m n h := by
  by_cases hi : actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  have hdz := actualSharedPairWeight_density_ne_zero P hN f z hz
  by_cases hu : m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z)
  · by_cases hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
        longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
          [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]
    · have he := actualSharedPairedCRTPhase_eq_common_reciprocal i z m n hm0 hu.1 hu.2 hc
        (actualSharedWeight_composite_squarefree hN f i hdi) (actualSharedWeight_composite_squarefree hN f z hdz)
        (actualSharedShort_coprime_fixed i z (hf i hdi))
        (sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
        (actualSharedCommonDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
      simp only [actualSharedCommonGatedPhase, dite_eq_left hm0, ite_eq_left hu, ite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedCommonGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, ite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedCommonGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

end

end Erdos287.PairPrimeMoment
