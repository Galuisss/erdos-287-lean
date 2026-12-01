import Erdos287.RootDistributionReduction.ActualUnitRegularData
import Erdos287.RootDistributionReduction.UnitRegularEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
  {hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {T : Finset ℕ} {short : ℕ}

def actualUnitLeftRootMass (f : ArithmeticFunction ℂ)
    (d : ActualUnitGoodPairLabel A e N hN T short) : ℝ :=
  ∑ a ∈ retainedAuxiliaryRoots A e (d.val (false, false)),
    ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f
      (d.val (false, false)) (d.val (false, true))
      (actualUnitGoodPairLabel_good d).1.2.1 a‖

def actualUnitRightRootMass (f : ArithmeticFunction ℂ)
    (d : ActualUnitGoodPairLabel A e N hN T short) : ℝ :=
  ∑ a ∈ retainedAuxiliaryRoots A e (d.val (true, false)),
    ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f
      (d.val (true, false)) (d.val (true, true))
      (actualUnitGoodPairLabel_good d).2.2.1 a‖

theorem actualUnitGlobalCoefficient_energy (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (t : ActualUnitRegularIndex A e N hN T short)
    (hV₁ : ∀ v ∈ V, v < actualUnitLeftPrimeModulus t.1)
    (hV₂ : ∀ v ∈ V, v < actualUnitRightPrimeModulus t.1) :
    ‖actualUnitGlobalCoefficient f V β t‖ ^ 2 ≤
      (actualUnitLeftRootMass f t.1 * actualUnitRightRootMass f t.1) ^ 2 *
        (∑ v ∈ V, ‖β v‖ ^ 2) ^ 2 /
          ((actualUnitLeftPrimeModulus t.1 : ℝ) * actualUnitRightPrimeModulus t.1) := by
  have h := actualUnitGoodPairLabel_good t.1
  letI : NeZero (t.1.val (false, true) * short) := ⟨h.1.2.2.2.1.ne'⟩
  letI : NeZero (t.1.val (true, true) * short) := ⟨h.2.2.2.2.1.ne'⟩
  unfold actualUnitGlobalCoefficient actualUnitLeftRootMass actualUnitRightRootMass
  apply unitRootRegularCoefficient_energy
  · intro a ha
    exact canonicalPrimeResidue_coprime A _ e _ _ a h.1.2.1
      h.1.2.2.2.2.1 h.1.2.2.2.2.2 ha
  · intro a ha
    exact canonicalPrimeResidue_coprime A _ e _ _ a h.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2 ha
  · exact hV₁
  · exact hV₂

theorem actualUnitLeftRootMass_M26 (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ActualUnitGoodPairLabel A e N hN T short)
    (hr : 0 < d.val (false, true)) (hrN : (d.val (false, true) : ℝ) ≤ N ^ (3 : ℕ)) :
    actualUnitLeftRootMass f d ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have h := (actualUnitGoodPairLabel_good d).1
  exact actual_retainedRootWFWeight_l1_M26 A _ e hN f hf _ _
    h.1 h.2.1 h.2.2.1 hr hrN

theorem actualUnitRightRootMass_M26 (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ActualUnitGoodPairLabel A e N hN T short)
    (hr : 0 < d.val (true, true)) (hrN : (d.val (true, true) : ℝ) ≤ N ^ (3 : ℕ)) :
    actualUnitRightRootMass f d ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have h := (actualUnitGoodPairLabel_good d).2
  exact actual_retainedRootWFWeight_l1_M26 A _ e hN f hf _ _
    h.1 h.2.1 h.2.2.1 hr hrN

/-- The root labels and signed lambda/WF weights cost only the displayed
uniform divisor loss in the actual normalized reduced-frequency column. -/
theorem actualUnitGlobalCoefficient_energy_M26 (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (β : ℕ → ℂ) (t : ActualUnitRegularIndex A e N hN T short)
    (hV₁ : ∀ v ∈ V, v < actualUnitLeftPrimeModulus t.1)
    (hV₂ : ∀ v ∈ V, v < actualUnitRightPrimeModulus t.1) :
    ‖actualUnitGlobalCoefficient f V β t‖ ^ 2 ≤
      N ^ (8 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖ ^ 2) ^ 2 /
        ((actualUnitLeftPrimeModulus t.1 : ℝ) * actualUnitRightPrimeModulus t.1) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hm := (mem_pairLabelCarrier
    (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    T t.1.val).mp (mem_filter.mp t.1.property).1
  have h₁ := actualUnitLeftRootMass_M26 f hf t.1 (hT _ hm.2.1).1 (hT _ hm.2.1).2
  have h₂ := actualUnitRightRootMass_M26 f hf t.1 (hT _ hm.2.2.2).1 (hT _ hm.2.2.2).2
  have hmass : (actualUnitLeftRootMass f t.1 * actualUnitRightRootMass f t.1) ^ 2 ≤
      N ^ (8 / (10 : ℝ) ^ 18) := by
    apply (pow_le_pow_left₀ (mul_nonneg
      (sum_nonneg fun _ _ ↦ norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _))
      (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) 2).trans_eq
    rw [← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  exact (actualUnitGlobalCoefficient_energy f V β t hV₁ hV₂).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmass (sq_nonneg _)) (by positivity))

end

end Erdos287.PairPrimeMoment
