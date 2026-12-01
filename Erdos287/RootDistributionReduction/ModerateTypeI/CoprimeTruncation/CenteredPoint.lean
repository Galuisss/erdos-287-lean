import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.HBDensity
import Erdos287.RootDistributionReduction.ModerateTypeI.CenteredPoint

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

set_option backward.isDefEq.respectTransparency false in
theorem actualUnitSplitLabelPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (s aux r m : ℕ) (hm : 1 ≤ m) :
    ‖actualUnitLabelShortRow A e N hN f s aux r {1} (fun _ ↦ 1) m‖ ≤
      ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f s m 1 aux r‖ +
      actualSplitRootDensityMass A e N hN f s aux r := by
  classical
  by_cases h : actualPoissonLabelGood A e N s aux r
  · unfold actualUnitLabelShortRow actualSplitRootDensityMass
    rw [dite_eq_left h, dite_eq_left h]
    letI : NeZero (r * s) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * s))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRootShortRow_singleton_bound (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      Q (fun a ↦ canonicalPrimeResidue A _ e aux (r * s) a h.2.1 h.2.2.2.2.1) m
    have hc := rootColumnCoefficient_canonical A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f s m 1 aux r
      (by simpa only [mul_one] using hm) h.2.1 (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.2.1 h.2.2.2.2.2
    have he : (∑ a ∈ retainedAuxiliaryRoots A e aux,
        retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1 a *
          (if (m : ZMod Q) = (canonicalPrimeResidue A _ e aux (r * s) a h.2.1 h.2.2.2.2.1 : ZMod Q)
            then (1 : ℂ) else 0)) =
        rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f s m 1 aux r := by
      rw [hc]
      apply sum_congr rfl
      intro a ha
      simp only [retainedRootWFWeight, ZMod.natCast_eq_natCast_iff, Nat.mul_one m]
      rfl
    rw [he] at hb
    exact hb
  · rw [actualUnitLabelShortRow, dite_eq_right h, norm_zero]
    exact add_nonneg (norm_nonneg _) (actualSplitRootDensityMass_nonneg A e N hN f s aux r)

end

end Erdos287.PairPrimeMoment
