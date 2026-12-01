import Erdos287.RootDistributionReduction.ModerateTypeI.SingleTail
import Erdos287.RootDistributionReduction.ModerateTypeI.SharpRows
import Erdos287.RootDistributionReduction.ActualUnitTruncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

def unitRootSingleCutoff {ι : Type*} (S : Finset ι) (C : ι → ℂ) (M : ℝ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, C a * unitSingleCutoffCount M q (c a) V β

def unitRootSingleTruncation {ι : Type*} (S : Finset ι) (C : ι → ℂ) (N M : ℝ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊).erase 0,
    unitSingleRootFrequency M q (c a) V β h

theorem unitRootSingleCutoff_eq_rows {ι : Type*} (S : Finset ι) (C : ι → ℂ) (M : ℝ)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) :
    unitRootSingleCutoff S C M q c V β =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        unitRootShortRow S C q c V β u := by
  unfold unitRootSingleCutoff unitSingleCutoffCount unitRootShortRow
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro a ha
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitRootSingleCutoff_tail_M26 {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (q : ℕ) [NeZero q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime q)
    (V : Finset ℕ) (β : ℕ → ℂ) :
    ‖unitRootSingleCutoff S C M q c V β - unitRootSingleTruncation S C N M q c V β‖ ≤
      (∑ a ∈ S, ‖C a‖) * ((2 * (q : ℝ) * ∑ v ∈ V, ‖β v‖) * N ^ (-90 : ℝ)) := by
  unfold unitRootSingleCutoff unitRootSingleTruncation
  rw [← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a ha
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (unitSingleCutoffCount_tail_M26 hN hM hMN q (c a) (hc a ha) V β)
    (norm_nonneg _)

def actualUnitLabelSingleTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (short aux r : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootSingleTruncation (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      N M q (fun a ↦ canonicalPrimeResidue A _ e aux (r * short) a h.2.1 h.2.2.2.2.1) V β
  else 0

/-- First Poisson summation for every genuine lambda/WF root column. -/
theorem actualUnitLabelSingleTruncation_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (hmain : ((r * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    ‖(∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
      actualUnitLabelShortRow A e N hN f short aux r V β u) -
      actualUnitLabelSingleTruncation A e N hN f short aux r M V β‖ ≤
        N ^ (-85 : ℝ) * ∑ v ∈ V, ‖β v‖ := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h2 : (2 : ℝ) ≤ N := by
    have hv := log_scale_lower_M26 hN
    have hl := Real.log_le_self hN0.le
    linarith only [hv, hl]
  unfold actualUnitLabelShortRow actualUnitLabelSingleTruncation
  by_cases h : actualPoissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hq : (q : ℝ) ≤ N ^ (3 : ℕ) :=
      (canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.1 hmain).trans (by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hN1
          (by norm_num : (11 / 20 : ℝ) ≤ (3 : ℕ)))
    rw [← unitRootSingleCutoff_eq_rows]
    apply (unitRootSingleCutoff_tail_M26 _ _ hN hM hMN q _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux (r * short) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha)
      V β).trans
    have hmass := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux r h.1 h.2.1 h.2.2.1 hr hrN
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) *
          ((N * N ^ (3 : ℕ) * ∑ v ∈ V, ‖β v‖) * N ^ (-90 : ℝ)) := by
        apply mul_le_mul hmass _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hq (Nat.cast_nonneg _) hN0.le)
          (sum_nonneg (fun _ _ ↦ norm_nonneg _))
      _ = N ^ (-86 + 2 / (10 : ℝ) ^ 18) * ∑ v ∈ V, ‖β v‖ := by
        calc
          _ = (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (1 : ℝ) * N ^ (3 : ℝ) * N ^ (-90 : ℝ)) *
              ∑ v ∈ V, ‖β v‖ := by rw [Real.rpow_one, Real.rpow_ofNat]; ring
          _ = _ := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
            congr 2
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (sum_nonneg (fun _ _ ↦ norm_nonneg _))
  · simp only [dite_eq_right h, mul_zero, sum_const_zero, sub_self, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
