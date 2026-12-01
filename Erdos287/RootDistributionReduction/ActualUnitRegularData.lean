import Erdos287.RootDistributionReduction.UnitRootRegularCarrier
import Erdos287.RootDistributionReduction.ActualUnitSectors

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitGoodPairLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (T : Finset ℕ) (short : ℕ) : Finset (LabelRole → ℕ) := by
  classical
  exact (pairLabelCarrier
    (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T).filter
    (fun d ↦ actualPoissonLabelGood A e N short (d (false, false)) (d (false, true)) ∧
      actualPoissonLabelGood A e N short (d (true, false)) (d (true, true)))

abbrev ActualUnitGoodPairLabel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (T : Finset ℕ) (short : ℕ) :=
  {d : LabelRole → ℕ // d ∈ actualUnitGoodPairLabels A e N hN T short}

abbrev ActualUnitRegularIndex {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (T : Finset ℕ) (short : ℕ) :=
  Σ _ : ActualUnitGoodPairLabel A e N hN T short, ℤ × ℤ

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
  {hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {T : Finset ℕ} {short : ℕ}

theorem actualUnitGoodPairLabel_good (d : ActualUnitGoodPairLabel A e N hN T short) :
    actualPoissonLabelGood A e N short (d.val (false, false)) (d.val (false, true)) ∧
      actualPoissonLabelGood A e N short (d.val (true, false)) (d.val (true, true)) := by
  classical
  exact (mem_filter.mp d.property).2

def actualUnitLeftPrimeModulus (d : ActualUnitGoodPairLabel A e N hN T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * d.val (false, false) *
      (d.val (false, true) * short))

def actualUnitRightPrimeModulus (d : ActualUnitGoodPairLabel A e N hN T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * d.val (true, false) *
      (d.val (true, true) * short))

instance actualUnitLeftPrimeModulus_neZero (d : ActualUnitGoodPairLabel A e N hN T short) :
    NeZero (actualUnitLeftPrimeModulus d) := by
  have h := actualUnitGoodPairLabel_good d
  exact ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩

instance actualUnitRightPrimeModulus_neZero (d : ActualUnitGoodPairLabel A e N hN T short) :
    NeZero (actualUnitRightPrimeModulus d) := by
  have h := actualUnitGoodPairLabel_good d
  exact ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩

def actualUnitGlobalModulus (t : ActualUnitRegularIndex A e N hN T short) : ℕ :=
  Nat.lcm (actualUnitLeftPrimeModulus t.1) (actualUnitRightPrimeModulus t.1)

instance actualUnitGlobalModulus_neZero (t : ActualUnitRegularIndex A e N hN T short) :
    NeZero (actualUnitGlobalModulus t) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne (actualUnitLeftPrimeModulus t.1))
    (NeZero.ne (actualUnitRightPrimeModulus t.1))⟩

def actualUnitGlobalCarrier (negative : Bool) (M : ℝ) :
    Finset (ActualUnitRegularIndex A e N hN T short) := by
  classical
  exact (actualUnitGoodPairLabels A e N hN T short).attach.sigma
    (fun d ↦ unitRegularCarrier negative N M (actualUnitLeftPrimeModulus d) (actualUnitRightPrimeModulus d))

/-- The literal lambda/WF/root b-column. All short Fourier coefficients
and the true reduced-frequency relation remain in this finite coefficient. -/
def actualUnitGlobalCoefficient (f : ArithmeticFunction ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (t : ActualUnitRegularIndex A e N hN T short) : ℂ :=
  let h := actualUnitGoodPairLabel_good t.1
  letI : NeZero (t.1.val (false, true) * short) := ⟨h.1.2.2.2.1.ne'⟩
  letI : NeZero (t.1.val (true, true) * short) := ⟨h.2.2.2.2.1.ne'⟩
  unitRootRegularCoefficient
    (retainedAuxiliaryRoots A e (t.1.val (false, false))) (retainedAuxiliaryRoots A e (t.1.val (true, false)))
    (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f
      (t.1.val (false, false)) (t.1.val (false, true)) h.1.2.1)
    (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f
      (t.1.val (true, false)) (t.1.val (true, true)) h.2.2.1)
    (actualUnitLeftPrimeModulus t.1) (actualUnitRightPrimeModulus t.1)
    (fun a ↦ canonicalPrimeResidue A _ e (t.1.val (false, false)) (t.1.val (false, true) * short) a
      h.1.2.1 h.1.2.2.2.2.1)
    (fun a ↦ canonicalPrimeResidue A _ e (t.1.val (true, false)) (t.1.val (true, true) * short) a
      h.2.2.1 h.2.2.2.2.2.1) V β t.2

theorem actualUnitGlobalCoefficient_h_independent (f : ArithmeticFunction ℂ) (V : Finset ℕ)
    (β : ℕ → ℂ) (d : ActualUnitGoodPairLabel A e N hN T short) (h₁ h₂ b : ℤ) :
    actualUnitGlobalCoefficient f V β ⟨d, (h₁, b)⟩ = actualUnitGlobalCoefficient f V β ⟨d, (h₂, b)⟩ := rfl

theorem actualUnitGlobalCoefficient_zero_left (f : ArithmeticFunction ℂ) (V : Finset ℕ)
    (β : ℕ → ℂ) (t : ActualUnitRegularIndex A e N hN T short)
    (hz : f (t.1.val (false, true)) = 0) : actualUnitGlobalCoefficient f V β t = 0 := by
  simp only [actualUnitGlobalCoefficient, unitRootRegularCoefficient, retainedRootWFWeight,
    squarefreeArithmeticFactor_apply, hz, ite_self, mul_zero, zero_mul, sum_const_zero]

theorem actualUnitGlobalCoefficient_zero_right (f : ArithmeticFunction ℂ) (V : Finset ℕ)
    (β : ℕ → ℂ) (t : ActualUnitRegularIndex A e N hN T short)
    (hz : f (t.1.val (true, true)) = 0) : actualUnitGlobalCoefficient f V β t = 0 := by
  simp only [actualUnitGlobalCoefficient, unitRootRegularCoefficient, retainedRootWFWeight,
    squarefreeArithmeticFactor_apply, hz, ite_self, mul_zero, star_zero, zero_mul, sum_const_zero]

def actualUnitEffectiveCarrier (negative : Bool) (M : ℝ) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) : Finset (ActualUnitRegularIndex A e N hN T short) := by
  classical
  exact (actualUnitGlobalCarrier negative M).filter (fun t ↦ actualUnitGlobalCoefficient f V β t ≠ 0)

end

end Erdos287.PairPrimeMoment
