import Erdos287.RootDistributionReduction.ModerateTypeI.JointSingleTail
import Erdos287.RootDistributionReduction.ModerateTypeI.ActualPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

def unitRootJointTruncation {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (N M : ℝ) (Q : ℕ) [NeZero Q] (c : ι → ℕ) (v : ℕ) : ℂ :=
  ∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊typeIPowerHeight N M Q⌋₊).erase 0,
    unitSingleSchwartzFrequency ψ Q (c a) {v} (fun _ ↦ 1) h

theorem unitRootShortRow_product_singleton {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (u v : ℕ) :
    unitRootShortRow S C Q c {1} (fun _ ↦ 1) (u * v) =
      ∑ a ∈ S, C a * unitShortColumn {v} (fun _ ↦ 1) Q (c a) u := by
  simp only [unitRootShortRow, unitShortColumn, sum_singleton, one_mul, typeIResidueTest_product]

theorem unitRootJointCutoff_tail_M26 {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i X Z B v : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hZB : Z ≤ B) (hv : 0 < v) (hMv : M * v ≤ Y)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (hc : ∀ a ∈ S, (c a).Coprime Q) (hQN : (Q : ℝ) ≤ N ^ (3 : ℕ)) :
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖(∑ u ∈ Icc 0 B, ψ u * unitRootShortRow S C Q c {1} (fun _ ↦ 1) (u * v)) -
      unitRootJointTruncation S C ψ N M Q c v‖ ≤ (∑ a ∈ S, ‖C a‖) * N ^ (-97 : ℝ) := by
  classical
  intro ψ
  have he : (∑ u ∈ Icc 0 B, ψ u * unitRootShortRow S C Q c {1} (fun _ ↦ 1) (u * v)) =
      ∑ a ∈ S, C a * ∑ u ∈ Icc 0 B, ψ u * unitShortColumn {v} (fun _ ↦ 1) Q (c a) u := by
    simp only [unitRootShortRow_product_singleton, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro u hu
    ring
  rw [he, unitRootJointTruncation, ← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a ha
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (typeIJointSchwartz_unit_tail_M26 hN M Y hM hY j i X Z B v hR hZB hv hMv Q (c a) (hc a ha) hQN)
    (norm_nonneg _)

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualUnitLabelJointTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (M : ℝ) (aux q v : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootJointTruncation (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux q h.2.1)
      ψ N M Q (fun a ↦ canonicalPrimeResidue A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1) v
  else 0

theorem actualUnitLabelJointTruncation_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i X Z B v : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hZB : Z ≤ B) (hv : 0 < v) (hMv : M * v ≤ Y)
    (f : ArithmeticFunction ℂ) (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux q : ℕ) (hq : q ∈ typeIWFCarrier N) :
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖(∑ u ∈ Icc 0 B, ψ u * actualUnitLabelShortRow A e N hN f 1 aux q {1} (fun _ ↦ 1) (u * v)) -
      actualUnitLabelJointTruncation A e N hN f ψ M aux q v‖ ≤ N ^ (-96 : ℝ) := by
  classical
  intro ψ
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hqb := typeIWFCarrier_bounds hN0 hq
  have hq3 : (q : ℝ) ≤ N ^ (3 : ℕ) := by
    apply hqb.2.trans
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  unfold actualUnitLabelShortRow actualUnitLabelJointTruncation
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (q * 1))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hQ : (Q : ℝ) ≤ N ^ (3 : ℕ) :=
      (canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.1 (by simpa only [mul_one] using hqb.2)).trans (by
        rw [← Real.rpow_natCast N 3]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    apply (unitRootJointCutoff_tail_M26 _ _ hN M Y hM hY j i X Z B v hR hZB hv hMv Q _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux (q * 1) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) hQ).trans
    have hm := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux q h.1 h.2.1 h.2.2.1 hqb.1 hq3
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-97 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = N ^ (-97 + 2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · simp only [dite_eq_right h, mul_zero, sum_const_zero, sub_self, norm_zero]
    positivity

end

end Erdos287.PairPrimeMoment
