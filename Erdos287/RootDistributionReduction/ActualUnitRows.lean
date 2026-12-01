import Erdos287.RootDistributionReduction.UnitRowExpansion
import Erdos287.RootDistributionReduction.ActualUnitSectors

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitLabelShortRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      q (fun a ↦ canonicalPrimeResidue A _ e aux (r * short) a h.2.1 h.2.2.2.2.1) V β u
  else 0

def actualUnitRootPairCutoff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    unitRootPairCutoff (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ h.2.2.1)
      M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V V β β
  else 0

theorem actualUnitRootPairCutoff_eq_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualUnitRootPairCutoff A e N hN f short aux₁ r₁ aux₂ r₂ M V β =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        (actualUnitLabelShortRow A e N hN f short aux₁ r₁ V β u *
          star (actualUnitLabelShortRow A e N hN f short aux₂ r₂ V β u)) := by
  classical
  unfold actualUnitRootPairCutoff actualUnitLabelShortRow
  by_cases h₁ : actualPoissonLabelGood A e N short aux₁ r₁
  · by_cases h₂ : actualPoissonLabelGood A e N short aux₂ r₂
    · simp only [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left (And.intro h₁ h₂)]
      letI : NeZero (r₁ * short) := ⟨h₁.2.2.2.1.ne'⟩
      letI : NeZero (r₂ * short) := ⟨h₂.2.2.2.1.ne'⟩
      letI : NeZero (A.primeSlopes (e (.inl 0)) *
          (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
        ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h₁.1.ne_zero) h₁.2.2.2.1).ne'⟩
      letI : NeZero (A.primeSlopes (e (.inl 0)) *
          (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
        ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h₂.1.ne_zero) h₂.2.2.2.1).ne'⟩
      exact unitRootPairCutoff_eq_rows _ _ _ _ _ _ _ _ _ _ _ _ _
    · have hnot : ¬(actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂) :=
        fun h ↦ h₂ h.2
      simp only [dite_eq_right hnot, dite_eq_right h₂, star_zero, mul_zero, sum_const_zero]
  · have hnot : ¬(actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂) :=
      fun h ↦ h₁ h.1
    simp only [dite_eq_right hnot, dite_eq_right h₁, zero_mul, mul_zero, sum_const_zero]

theorem finite_smooth_label_pairs (Q T : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) (M : ℝ) :
    (smoothRowSquare M (fun u ↦ ∑ r ∈ T, ∑ aux ∈ Q, F aux r u) : ℂ) =
      ∑ d ∈ pairLabelCarrier Q T, ∑ u ∈ Icc 0 ⌈5 * M⌉₊,
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
          (F (d (false, false)) (d (false, true)) u *
            star (F (d (true, false)) (d (true, true)) u)) := by
  classical
  rw [smoothRowSquare, complex_finset_sum]
  simp_rw [Complex.ofReal_mul, complex_norm_sq, pair_label_sum_algebra, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro u hu
  rw [DICutoff.schwartzPhi_apply]

def actualUnitShortRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short u : ℕ) : ℂ :=
  ∑ r ∈ T, ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    actualUnitLabelShortRow A e N hN f short aux r V β u

def actualSmoothUnitCutoff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualUnitRootPairCutoff A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

/-- Full finite lambda/WF dispersion for the literal centered short row. -/
theorem actualSmoothUnitCutoff_eq_square {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualSmoothUnitCutoff A e N hN f T V β short M =
      (smoothRowSquare M (actualUnitShortRow A e N hN f T V β short) : ℂ) := by
  unfold actualUnitShortRow
  rw [finite_smooth_label_pairs]
  simp only [actualSmoothUnitCutoff, actualUnitRootPairCutoff_eq_rows]

end

end Erdos287.PairPrimeMoment
