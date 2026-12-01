import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Unit
import Erdos287.RootDistributionReduction.ModerateTypeI.JointActualTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

def unitRootCommonTruncation {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v : ℕ) : ℂ :=
  ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
    unitSingleSchwartzFrequency ψ Q (c a) {v} (fun _ ↦ 1) h

theorem unitRootCommonCutoff_tail_M26 {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {N M H : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (ψ : 𝓢(ℝ, ℂ)) (B Q v : ℕ) [NeZero Q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime Q)
    (hQN : (Q : ℝ) ≤ N ^ (3 : ℕ)) (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hH : typeIPowerHeight N M Q ≤ H) :
    ‖(∑ u ∈ Icc 0 B, ψ u * unitRootShortRow S C Q c {1} (fun _ ↦ 1) (u * v)) -
      unitRootCommonTruncation S C ψ Q c H v‖ ≤ (∑ a ∈ S, ‖C a‖) * N ^ (-97 : ℝ) := by
  classical
  have he : (∑ u ∈ Icc 0 B, ψ u * unitRootShortRow S C Q c {1} (fun _ ↦ 1) (u * v)) =
      ∑ a ∈ S, C a * ∑ u ∈ Icc 0 B, ψ u * unitShortColumn {v} (fun _ ↦ 1) Q (c a) u := by
    simp only [unitRootShortRow_product_singleton, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro u hu
    ring
  rw [he, unitRootCommonTruncation, ← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a ha
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (unitSingleSchwartz_common_tail_M26 hN hM hMN ψ B Q (c a) v (hc a ha) hQN hψ hder hH) (norm_nonneg _)

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitLabelCommonTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (aux q v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootCommonTruncation (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1)
      ψ Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) H v
  else 0

theorem actualUnitLabelCommonTruncation_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M H Qmax : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (ψ : 𝓢(ℝ, ℂ)) (B v : ℕ) (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hH : typeIPowerHeight N M Qmax ≤ H)
    (f : ArithmeticFunction ℂ) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux q : ℕ) (hq : q ∈ typeIWFCarrier N)
    (hQmax : ((A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1)) : ℕ) : ℝ) ≤ Qmax) :
    ‖(∑ u ∈ Icc 0 B, ψ u * actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (u * v)) -
      actualUnitLabelCommonTruncation A e N hN f ψ H aux q v‖ ≤ N ^ (-96 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hqb := typeIWFCarrier_bounds hN0 hq
  have hq3 : (q : ℝ) ≤ N ^ (3 : ℕ) := by
    apply hqb.2.trans
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  unfold actualUnitLabelShortRow actualUnitLabelCommonTruncation
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hQsmall : (Q : ℝ) ≤ N ^ (11 / 20 : ℝ) :=
      canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.1 (by simpa only [mul_one] using hqb.2)
    have hQ : (Q : ℝ) ≤ N ^ (3 : ℕ) := hQsmall.trans (by
      rw [← Real.rpow_natCast N 3]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hH' : typeIPowerHeight N M Q ≤ H := (typeIPowerHeight_mono_modulus hN0.le hM hQmax).trans hH
    apply (unitRootCommonCutoff_tail_M26 _ _ hN hM hMN ψ B Q v _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha)
      hQ hψ hder hH').trans
    have hm := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux q h.1 h.2.1 h.2.2.1 hqb.1 hq3
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-97 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = N ^ (-97 + 2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · simp only [dite_eq_right h, mul_zero, sum_const_zero, sub_self, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
