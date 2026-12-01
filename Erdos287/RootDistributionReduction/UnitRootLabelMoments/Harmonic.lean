import Erdos287.RootDistributionReduction.ActualUnitRegularEnergy
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- A positive label set of polynomial size costs one logarithmic loss. -/
theorem positive_label_reciprocal_sum_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ r ∈ S, (r : ℝ)⁻¹) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  let R := ⌊N ^ (3 : ℕ)⌋₊
  have hsub : S ⊆ Icc 1 R := by
    intro r hr
    exact mem_Icc.mpr ⟨(hS r hr).1, Nat.le_floor (hS r hr).2⟩
  have hh : (∑ r ∈ Icc 1 R, (r : ℝ)⁻¹) ≤ 1 + Real.log R := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log R
  have hl : Real.log R ≤ 3 * Real.log N := by
    by_cases hz : R = 0
    · simp only [hz, Nat.cast_zero, Real.log_zero]
      linarith only [hv]
    · have hR : (R : ℝ) ≤ N ^ (3 : ℕ) := Nat.floor_le (by positivity)
      have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) hR
      rw [Real.log_pow] at h
      exact h
  calc
    _ ≤ ∑ r ∈ Icc 1 R, (r : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ 1 + Real.log R := hh
    _ ≤ (100 * Real.log N) ^ (1 : ℕ) := by simp only [pow_one]; linarith only [hl, hv]
    _ ≤ _ := regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20)

def pairLabelReciprocal (d : LabelRole → ℕ) : ℝ :=
  (d (false, false) : ℝ)⁻¹ * (d (false, true) : ℝ)⁻¹ *
    (d (true, false) : ℝ)⁻¹ * (d (true, true) : ℝ)⁻¹

theorem pairLabelReciprocal_nonneg (d : LabelRole → ℕ) : 0 ≤ pairLabelReciprocal d := by
  unfold pairLabelReciprocal
  positivity

theorem pairLabelReciprocal_sum (S T : Finset ℕ) :
    (∑ d ∈ pairLabelCarrier S T, pairLabelReciprocal d) =
      ((∑ aux ∈ S, (aux : ℝ)⁻¹) * (∑ r ∈ T, (r : ℝ)⁻¹)) ^ 2 := by
  classical
  rw [pairLabelCarrier, sum_image twoColumnLabels_injective.injOn]
  have he (p : (ℕ × ℕ) × (ℕ × ℕ)) :
      pairLabelReciprocal (twoColumnLabels p.1.1 p.1.2 p.2.1 p.2.2) =
        ((p.1.1 : ℝ)⁻¹ * (p.1.2 : ℝ)⁻¹) * ((p.2.1 : ℝ)⁻¹ * (p.2.2 : ℝ)⁻¹) := by
    simp only [pairLabelReciprocal, twoColumnLabels, Bool.false_eq_true, ite_false, ite_true]
    ring
  simp_rw [he]
  rw [sum_product]
  dsimp only
  rw [← sum_mul_sum, ← pow_two]
  congr 1
  rw [sum_product]
  dsimp only
  rw [← sum_mul_sum]

theorem pairLabelReciprocal_sum_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (S T : Finset ℕ)
    (hS : ∀ aux ∈ S, 0 < aux ∧ (aux : ℝ) ≤ N ^ (3 : ℕ))
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ d ∈ pairLabelCarrier S T, pairLabelReciprocal d) ≤ N ^ (4 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  rw [pairLabelReciprocal_sum]
  have hs := positive_label_reciprocal_sum_M26 hN S hS
  have ht := positive_label_reciprocal_sum_M26 hN T hT
  calc
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul hs ht (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (pos_of_M26_quarter_le hN),
        ← Real.rpow_mul_natCast (pos_of_M26_quarter_le hN).le]
      congr 1
      ring

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
  {hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {T : Finset ℕ} {short : ℕ}

theorem actual_retainedLabelCarrier_polynomial_bound
    (aux : ℕ) (haux : aux ∈ retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) :
    0 < aux ∧ (aux : ℝ) ≤ N ^ (3 : ℕ) := by
  refine ⟨retainedLabelCarrier_pos _
    (fun d hd ↦ (sieveMarkedCoefficients_support e (one_lt_of_M26_quarter_le hN) hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  apply (retained_merged_label_bound e (one_lt_of_M26_quarter_le hN) hh.1 hh.2).trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [sieveDelta])

/-- The common factor in both actual prime moduli. -/
def actualUnitModulusScale (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (short : ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * short

theorem actualUnitPrimeModulus_reciprocal (d : ActualUnitGoodPairLabel A e N hN T short) :
    ((actualUnitLeftPrimeModulus d : ℝ) * actualUnitRightPrimeModulus d)⁻¹ =
      pairLabelReciprocal d.val / (actualUnitModulusScale A e short : ℝ) ^ 2 := by
  simp only [actualUnitLeftPrimeModulus, actualUnitRightPrimeModulus,
    actualUnitModulusScale, Nat.cast_mul, pairLabelReciprocal, mul_inv_rev, div_eq_mul_inv,
    ]
  ring

/-- Every literal family of genuine labels inherits the same reciprocal mass bound. -/
theorem actualUnitGoodPairLabel_reciprocal_sum_M26
    (D : Finset (ActualUnitGoodPairLabel A e N hN T short))
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ d ∈ D, ((actualUnitLeftPrimeModulus d : ℝ) * actualUnitRightPrimeModulus d)⁻¹) ≤
      N ^ (4 / (10 : ℝ) ^ 18) / (actualUnitModulusScale A e short : ℝ) ^ 2 := by
  classical
  simp_rw [actualUnitPrimeModulus_reciprocal]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hsub : D.image Subtype.val ⊆ pairLabelCarrier
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T := by
    intro d hd
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp d.property).1
  rw [← sum_image Subtype.val_injective.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hsub (by intros; exact pairLabelReciprocal_nonneg _)).trans
  exact pairLabelReciprocal_sum_M26 hN _ T
    (fun aux haux ↦ actual_retainedLabelCarrier_polynomial_bound (hN := hN) aux haux) hT

end

end Erdos287.PairPrimeMoment
