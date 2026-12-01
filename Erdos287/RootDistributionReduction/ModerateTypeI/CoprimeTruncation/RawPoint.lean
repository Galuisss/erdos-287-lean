import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.GammaRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def unitRootPointKernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux m : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (fun a ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a h.2.1 : ℂ))
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) {1} (fun _ ↦ 1) m
  else 0

theorem actualUnitLabelShortRow_eq_point_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r m : ℕ) :
    actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m =
      squarefreeArithmeticFactor f r * unitRootPointKernel A e N hN (r * s) aux m := by
  classical
  have he : actualPoissonLabelGood A e N 1 aux (r * s) ↔ actualPoissonLabelGood A e N s aux r := by
    simp only [actualPoissonLabelGood, mul_one]
  unfold actualUnitLabelShortRow unitRootPointKernel
  by_cases h : actualPoissonLabelGood A e N s aux r
  · rw [dite_eq_left h, dite_eq_left (he.mpr h)]
    simp only [mul_one, unitRootShortRow, retainedRootWFWeight, mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · rw [dite_eq_right h, dite_eq_right (fun hh ↦ h (he.mp hh)), mul_zero]

theorem actualUnitPairPoint_eq_kernel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (s r m : ℕ) :
    (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      if (r * s, aux) ∈ P then actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m else 0) =
      squarefreeArithmeticFactor f r *
        ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
          if (r * s, aux) ∈ P then unitRootPointKernel A e N hN (r * s) aux m else 0 := by
  classical
  rw [mul_sum]
  apply sum_congr rfl
  intro aux ha
  by_cases hp : (r * s, aux) ∈ P
  · rw [ite_eq_left hp, ite_eq_left hp, actualUnitLabelShortRow_eq_point_kernel]
  · rw [ite_eq_right hp, ite_eq_right hp, mul_zero]

end

end Erdos287.PairPrimeMoment
