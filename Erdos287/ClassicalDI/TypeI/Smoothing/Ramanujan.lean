import Erdos287.ClassicalDI.TypeI.Smoothing.Truncation

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualFirstRamanujan_joint_density_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ) (v : ℕ)
    (hMv : M * v ≤ Y) (f : ArithmeticFunction ℂ) (q aux : ℕ)
    (hQ : (firstLabelModulus A e 1 aux q : ℝ) ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖actualFirstRamanujan A e N hN1 f ψ H 1 aux q v‖ ≤
      N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) * actualRootDensityMass A e N hN1 f q aux := by
  classical
  intro hN1 ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  unfold actualFirstRamanujan actualFirstLabelFunctional actualRootDensityMass
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e 1 aux q) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    have hb := unitRamanujanSchwartzFrequency_joint_sum_M26 (Threshold.legacy_quarter_le hN)
      M Y hM hY j i hR X Z v (firstLabelModulus A e 1 aux q) (by exact_mod_cast hMv) hQ H
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux,
          ‖retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN1) f aux q h.2.1 a‖ *
            (N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) /
              (firstLabelModulus A e 1 aux q).totient) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; ring
  · simp only [dite_eq_right h, norm_zero, mul_zero, le_refl]

theorem actualFirstRamanujan_joint_pair_sum_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ) (v : ℕ)
    (hMv : M * v ≤ Y) (f : ArithmeticFunction ℂ)
    (hf : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hQ : ∀ p ∈ P, (firstLabelModulus A e 1 p.2 p.1 : ℝ) ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖∑ p ∈ P, actualFirstRamanujan A e N hN1 f ψ H 1 p.2 p.1 v‖ ≤
      N ^ (30 * typeISmoothingExponent + 23 * DITail.omega) := by
  classical
  intro hN1 ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  have hd := actualRootDensityMass_sum_M0 A e hN f hf (by norm_num) T hT
  have hsum : (∑ p ∈ P, actualRootDensityMass A e N hN1 f p.1 p.2) ≤ N ^ (3 / (10 : ℝ) ^ 18) :=
    (sum_le_sum_of_subset_of_nonneg hP (fun p hp hnot => actualRootDensityMass_nonneg A e N hN1 f p.1 p.2)).trans
      (by simpa only [sum_product] using hd)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P, N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) *
        actualRootDensityMass A e N hN1 f p.1 p.2 :=
      sum_le_sum fun p hp => actualFirstRamanujan_joint_density_M0 A e hN M Y hM hY
        j i hR X Z v hMv f p.1 p.2 (hQ p hp)
    _ = N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) *
        ∑ p ∈ P, actualRootDensityMass A e N hN1 f p.1 p.2 := (mul_sum _ _ _).symm
    _ ≤ N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) * N ^ (3 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]; ring

end
end Erdos287.ClassicalDI.TypeI
