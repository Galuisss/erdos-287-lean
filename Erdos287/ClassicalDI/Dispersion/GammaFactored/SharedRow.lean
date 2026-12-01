import Erdos287.ClassicalDI.Dispersion.GammaFactored.Core
import Erdos287.ClassicalDI.SharedShort.FirstCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticWeights

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualDensityLabels retainedAuxiliaryRoots SieveModel.markedCoefficients retainedLabelCarrier

def unitShortLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ := by
  classical
  exact if h : poissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1) V β u
  else 0

theorem actualPairCarrierUnitShortRow_eq_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f : ArithmeticFunction ℂ)
    (Aux T : Finset ℕ) (short : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    SharedShort.actualPairCarrierUnitShortRow (A := A) (e := e) (S := Aux) (T := T) (short := short) P hN f V β u =
      ∑ aux ∈ Aux, ∑ r ∈ T, if (r * short, aux) ∈ P then
        unitShortLabel A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f short aux r V β u else 0 := by
  classical
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let F : ℕ × ℕ → ℂ := fun p => if (p.2 * short, p.1) ∈ P then
    unitShortLabel A e N hN1 f short p.1 p.2 V β u else 0
  have hh : SharedShort.actualPairCarrierUnitShortRow (A := A) (e := e) (S := Aux) (T := T) (short := short) P hN f V β u =
      ∑ d : ActualDensityLabel A e N Aux T short, F d.val := by
    unfold SharedShort.actualPairCarrierUnitShortRow
    simp only [Fintype.sum_sigma]
    apply sum_congr rfl
    intro d hd
    have hg := actualDensityLabel_good d
    simp only [F, unitShortLabel, dite_eq_left hg]
    unfold SharedShort.actualPairCarrierRootWeight actualDensityWeight
    by_cases hp : (d.val.2 * short, d.val.1) ∈ P
    · simp only [hp, ite_true]
      unfold unitRootShortRow
      letI : NeZero (d.val.2 * short) := ⟨hg.2.2.2.1.ne'⟩
      let Q := A.primeSlopes (e (.inl 0)) * (modulus A * d.val.1 * (d.val.2 * short))
      letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero hg.1.ne_zero) hg.2.2.2.1).ne'⟩
      exact Finset.sum_coe_sort (retainedAuxiliaryRoots A e d.val.1)
        (fun a => retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN1)
          f d.val.1 d.val.2 hg.2.1 a * unitShortColumn V β Q
            (canonicalPrimeResidue A preCutoff e d.val.1 (d.val.2 * short) a hg.2.1 hg.2.2.2.2.1) u)
    · simp only [hp, ite_false, zero_mul, sum_const_zero]
  rw [hh]
  calc
    _ = ∑ p ∈ actualDensityLabels A e N Aux T short, F p := Finset.sum_coe_sort _ _
    _ = ∑ p ∈ Aux ×ˢ T, F p := by
      rw [actualDensityLabels, sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hg : poissonLabelGood A e N short p.1 p.2
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        dsimp [F]
        by_cases hguard : (p.2 * short, p.1) ∈ P
        · rw [ite_eq_left hguard, unitShortLabel, dite_eq_right hg]
        · rw [ite_eq_right hguard]
    _ = _ := by rw [sum_product]

 theorem unitShortLabel_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    unitShortLabel A e N hN (coprimeWFFactor f short) short aux r V β u =
      (if r.Coprime short then (1 : ℂ) else 0) * unitShortLabel A e N hN f short aux r V β u := by
  classical
  by_cases hg : poissonLabelGood A e N short aux r
  · simp only [unitShortLabel, dite_eq_left hg]
    unfold unitRootShortRow retainedRootWFWeight
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [squarefree_coprimeWFFactor]
    by_cases hc : r.Coprime short
    · rw [ite_eq_left hc, ite_eq_left hc, one_mul]
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp only [mul_zero, zero_mul]
  · simp only [unitShortLabel, dite_eq_right hg, mul_zero]

 theorem unitShortLabel_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    unitShortLabel A e N hN f short aux r V β u =
      ∑ v ∈ V, β v * unitLabelPoint A e N hN f short aux r (u * v) := by
  classical
  unfold unitShortLabel unitLabelPoint
  split_ifs
  · unfold unitRootShortRow unitShortColumn
    simp only [sum_singleton, one_mul, typeIResidueTest_product, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro a ha
    ring
  · simp only [mul_zero, sum_const_zero]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
