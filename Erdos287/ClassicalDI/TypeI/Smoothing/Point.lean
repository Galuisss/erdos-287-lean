import Erdos287.ClassicalDI.TypeI.PointMass

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualUnitLabelPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux m : ℕ) : ℂ := by
  classical
  exact if h : Dispersion.poissonLabelGood A e N 1 aux q then
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := firstLabelModulus A e 1 aux q
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux (q * 1) a h.2.1 h.2.2.2.2.1)
      {1} (fun _ => 1) m
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem actualUnitLabelPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (q aux m : ℕ) (hm : 1 ≤ m) :
    ‖actualUnitLabelPoint A e N hN f q aux m‖ ≤
      ‖rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN)
        f 1 m 1 aux q‖ + actualRootDensityMass A e N hN f q aux := by
  classical
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · unfold actualUnitLabelPoint actualRootDensityMass
    rw [dite_eq_left h, dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := firstLabelModulus A e 1 aux q
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRootShortRow_singleton_bound (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux (q * 1) a h.2.1 h.2.2.2.2.1) m
    have hc := rootColumnCoefficient_canonical A preCutoff e (SieveModel.markedCoefficients e N hN)
      f 1 m 1 aux q (by simpa only [mul_one] using hm) h.2.1
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.2.1 h.2.2.2.2.2
    have he : (∑ a ∈ retainedAuxiliaryRoots A e aux,
        retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux q h.2.1 a *
          (if (m : ZMod Q) =
            (canonicalPrimeResidue A preCutoff e aux (q * 1) a h.2.1 h.2.2.2.2.1 : ZMod Q)
            then (1 : ℂ) else 0)) =
        rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN)
          f 1 m 1 aux q := by
      rw [hc]
      apply sum_congr rfl
      intro a ha
      simp only [retainedRootWFWeight]
      simp only [ZMod.natCast_eq_natCast_iff, Nat.mul_one m]
      rfl
    rw [he] at hb
    simpa only [Q, firstLabelModulus, mul_one] using hb
  · rw [actualUnitLabelPoint, dite_eq_right h, norm_zero]
    exact add_nonneg (norm_nonneg _) (actualRootDensityMass_nonneg A e N hN f q aux)

def actualUnitPointOnPairs {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (m : ℕ) : ℂ :=
  ∑ p ∈ S, actualUnitLabelPoint A e N hN f p.1 p.2 m

theorem actualUnitPointOnPairs_bound_M0 {n H : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ sieveDimension) (hH' : H + 1 ≤ 3000000000000000000)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N)
    (S : Finset (ℕ × ℕ))
    (hS : S ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (m R : ℕ) (hm : 1 ≤ m) (hMR : m ≤ A.primeForm (e (.inl 0)) R) (hRN : (R : ℝ) ≤ 40 * N) :
    ‖actualUnitPointOnPairs A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f S m‖ ≤
      N ^ (4 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have h4 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
      (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have hp := actual_root_point_norm_mass_M0 A e hD hN f hf hH T m R hm hMR hRN
  have hd := actualRootDensityMass_sum_M0 A e hN f hf hH' T hT
  unfold actualUnitPointOnPairs
  calc
    _ ≤ ∑ p ∈ S,
        (‖rootColumnCoefficient A preCutoff e
          (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
          f 1 m 1 p.2 p.1‖ +
          actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f p.1 p.2) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun p hp => actualUnitLabelPoint_bound A e N _ f p.1 p.2 m hm))
    _ ≤ ∑ p ∈ T ×ˢ retainedLabelCarrier
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support,
        (‖rootColumnCoefficient A preCutoff e
          (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
          f 1 m 1 p.2 p.1‖ +
          actualRootDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f p.1 p.2) :=
      sum_le_sum_of_subset_of_nonneg hS (fun p hp hnot => add_nonneg (norm_nonneg _)
        (actualRootDensityMass_nonneg A e N _ f p.1 p.2))
    _ ≤ 2 * N ^ (3 / (10 : ℝ) ^ 18) := by
      simp only [sum_product, sum_add_distrib]
      linarith only [hp, hd]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end
end Erdos287.ClassicalDI.TypeI
