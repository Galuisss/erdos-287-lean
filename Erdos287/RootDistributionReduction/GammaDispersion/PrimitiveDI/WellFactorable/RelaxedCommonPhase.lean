import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonGated

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedIntegerRoot
  actualDensityWeight actualPairCarrierRootWeight actualSharedStaticCommonExpression actualSharedFrozenCommonExpression

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedWeightedPhase_eq_common_of_fixed_coprime {s : ℕ}
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : ActualDensityRoot A e N Aux WF s) (hs : s.Coprime (actualSharedFixedModulus i z))
    (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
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
        (actualSharedWeight_composite_squarefree hN f i hdi) (actualSharedWeight_composite_squarefree hN f z hdz) hs
        (sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
        (actualSharedCommonDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
      simp only [actualSharedCommonGatedPhase, dite_eq_left hm0, ite_eq_left hu, ite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedCommonGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, ite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedCommonGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

theorem actualSharedCommonGatedPhase_dynamic_base_of_fixed_coprime
    (i z : ActualDensityRoot A e N Aux WF 1) (s : ℕ)
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (hs : s.Coprime (actualSharedFixedModulus i z)) (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    actualSharedCommonGatedPhase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n h =
      actualSharedStaticCommonGatedExpression i z s m n hm0 h := by
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  have hmEq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hnEq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  rw [actualSharedCommonGatedPhase_dynamic_normalized i z s hi hz m n hm0 h]
  unfold actualSharedStaticCommonGatedExpression
  by_cases hgap : m / Nat.gcd m n ≡ n / Nat.gcd m n [MOD s]
  · simp only [ite_eq_left hgap]
    have he := actualSharedFrozenCommon_gated_support i z s d dL dR m' n' hi hz hs hgap
      (sharedShortDifferenceQuotient s m' n') h
    rw [hmEq, hnEq] at he
    unfold actualSharedStaticCommonExpression
    exact he
  · simp only [ite_eq_right hgap]
    split_ifs with hu hc
    · have hg := actualSharedCommonDifferenceQuotient_spec (actualSharedDynamicRoot i hi)
        (actualSharedDynamicRoot z hz) m n hu.1 hu.2 hc
      have hdvd : (s : ℤ) ∣ (m' : ℤ) - n' := ⟨sharedShortDifferenceQuotient s m' n', hg⟩
      exact (hgap (Nat.modEq_iff_dvd.mpr hdvd).symm).elim
    all_goals rfl

end

end Erdos287.PairPrimeMoment
