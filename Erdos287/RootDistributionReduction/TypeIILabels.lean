import Erdos287.RootDistributionReduction.RetainedLabels
import Erdos287.RootDistributionReduction.TypeIIDomain
import Erdos287.RootDistributionReduction.RootParameter
import Erdos287.TypeIIDeletions.LabelProduct

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients TypeIIDeletions AffineDivisorMean Finset

/-- The original retained label and the long WF label divide the two literal
column values, with the retained label already squarefree. -/
theorem retained_class_label_divisibility {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (d f : Fin n → ℕ) (r s u v : ℕ)
    (hd : ∀ l, Squarefree (d l)) (hf : ∀ l, Squarefree (f l))
    (hr : 0 < r) (hs : 0 < s) (hm : 1 ≤ u * v)
    (hc : rootCRTCompatible A U (e (.inl 1)) (extendDivisor e d) (extendDivisor e f) (r * s))
    (hclass : u * v ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A U (e (.inl 1))
      (extendDivisor e d) (extendDivisor e f) (r * s))
      [MOD primeModulus A U (e (.inl 0))
        (addSiftingDivisor (extendDivisor e d) (e (.inl 1)) (r * s)) (extendDivisor e f)]) :
    Squarefree (∏ l, Nat.lcm (d l) (f l)) ∧
      (∏ l, Nat.lcm (d l) (f l)) ∣
        ∏ l, (scaledPrimeVariableValue A (e (.inl 0)) (e (.inl 1)) (e (.inr l))
          ((A.primeSlopes (e (.inl 1)) * u) * v)).natAbs ∧
      r ∣ (((((A.primeSlopes (e (.inl 1)) * u * v : ℕ) : ℤ) -
        templateRootDifference A (e (.inl 0)) (e (.inl 1))) / (s : ℤ))).natAbs := by
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e d) (extendDivisor e f) (r * s) (u * v) hm hc hclass
  have hret := (extendDivisor_lcm_root_iff A e d f _).mp hroot.2.2
  refine ⟨retained_merged_product_squarefree A e hroot.1 d f hd hf hret, ?_, ?_⟩
  · apply prod_dvd_prod_of_dvd
    intro l hl
    have hlabels := root_original_labels_divide_primeVariableValue A U (e (.inl 0)) (e (.inl 1)) (e (.inr l))
      (extendDivisor e d) (extendDivisor e f) (r * s) (u * v) hc hclass
    have heq : (A.primeSlopes (e (.inl 1)) * u) * v = A.primeSlopes (e (.inl 1)) * (u * v) := mul_assoc _ _ _
    rw [heq, scaledPrimeVariableValue_mul]
    apply Nat.lcm_dvd
    · apply Int.natCast_dvd.mp
      exact dvd_mul_of_dvd_right (by simpa only [extendDivisor_retained] using hlabels.1) _
    · apply Int.natCast_dvd.mp
      exact dvd_mul_of_dvd_right (by simpa only [extendDivisor_retained] using hlabels.2) _
  · exact Int.natCast_dvd.mp (primeClass_quotient_divisibility A U (e (.inl 0)) (e (.inl 1))
      (extendDivisor e d) (extendDivisor e f) r s u v hr hs hm hc hclass).1

 theorem region_polynomial_label {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (R : Region (Fin n))
    (hf : R.factors = univ)
    (hA : R.slope = fun l ↦ A.primeSlopes (e (.inr l)))
    (hB : R.intercept = fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l)))
    (ha : R.root = templateRootDifference A (e (.inl 0)) (e (.inl 1)))
    (z : Index) (col : Bool) :
    R.labelValue z (col, false) =
      ∏ l, (scaledPrimeVariableValue A (e (.inl 0)) (e (.inl 1)) (e (.inr l))
        (z.1 * z.column col)).natAbs := by
  unfold Region.labelValue Region.factorValue
  rw [hf]
  simp only [Bool.false_eq_true, ite_false, hA, hB, ha, root_dispersion_affine_value]
 theorem region_quotient_label {ι : Type*} (R : Region ι) (z : Index) (col : Bool) :
    R.labelValue z (col, true) =
      ((((z.1 * z.column col : ℕ) : ℤ) - R.root) / (z.2.1 : ℤ)).natAbs := by
  rfl

def twoColumnLabels (q₁ r₁ q₂ r₂ : ℕ) : LabelRole → ℕ :=
  fun role ↦ if role.2 then (if role.1 then r₂ else r₁) else (if role.1 then q₂ else q₁)

theorem twoColumnLabels_mem {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (q₁ r₁ q₂ r₂ : ℕ)
    (hq₁ : q₁ ∣ R.labelValue z (false, false) ∧ Squarefree q₁)
    (hr₁ : r₁ ∣ R.labelValue z (false, true) ∧ Squarefree r₁)
    (hq₂ : q₂ ∣ R.labelValue z (true, false) ∧ Squarefree q₂)
    (hr₂ : r₂ ∣ R.labelValue z (true, true) ∧ Squarefree r₂) :
    twoColumnLabels q₁ r₁ q₂ r₂ ∈ squarefreeLabelTuples (R.labelValue z) := by
  have hlabels : ∀ role, twoColumnLabels q₁ r₁ q₂ r₂ role ∣ R.labelValue z role ∧
      Squarefree (twoColumnLabels q₁ r₁ q₂ r₂ role) := by
    rintro ⟨col, quo⟩
    cases col <;> cases quo
    · exact hq₁
    · exact hr₁
    · exact hq₂
    · exact hr₂
  apply (R.labels_subset hz {twoColumnLabels q₁ r₁ q₂ r₂} ?_)
    (mem_singleton_self _)
  intro d hd role
  rw [mem_singleton.mp hd]
  exact hlabels role

attribute [local irreducible] sieveDimension M26

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj

theorem actualTypeIIRegion_polynomial_label (z : Index) (col : Bool) :
    (R).labelValue z (col, false) =
      ∏ l, (scaledPrimeVariableValue A (e (.inl 0)) (e (.inl 1)) (e (.inr l))
        (z.1 * z.column col)).natAbs :=
  region_polynomial_label A e (R) rfl rfl rfl rfl z col

theorem actualTypeIIRegion_quotient_label (z : Index) (col : Bool) :
    (R).labelValue z (col, true) =
      ((((z.1 * z.column col : ℕ) : ℤ) - templateRootDifference A (e (.inl 0)) (e (.inl 1))) /
        (z.2.1 : ℤ)).natAbs :=
  region_quotient_label (R) z col


/-- Each actual retained coefficient pair and squarefree-clipped WF factor is
an admissible pair of the existing B5 polynomial/quotient divisor labels. -/
theorem actualTypeIIRegion_class_labels (z : Index) (col : Bool) (r short u v : ℕ)
    (houter : z.1 = A.primeSlopes (e (.inl 1)) * u)
    (hshort : z.2.1 = short) (hcolumn : z.column col = v)
    (d f : Fin n → ℕ)
    (hd : d ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hf : f ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hr : 0 < r) (hs : 0 < short) (hm : 1 ≤ u * v) (hsfr : Squarefree r)
    (hc : rootCRTCompatible A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d) (extendDivisor e f) (r * short))
    (hclass : u * v ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A (preSieveCutoff sieveDimension) (e (.inl 1))
      (extendDivisor e d) (extendDivisor e f) (r * short))
      [MOD primeModulus A (preSieveCutoff sieveDimension) (e (.inl 0))
        (addSiftingDivisor (extendDivisor e d) (e (.inl 1)) (r * short)) (extendDivisor e f)]) :
    ((∏ l, Nat.lcm (d l) (f l)) ∣ (R).labelValue z (col, false) ∧
      Squarefree (∏ l, Nat.lcm (d l) (f l))) ∧
      (r ∣ (R).labelValue z (col, true) ∧ Squarefree r) := by
  have hlabels := retained_class_label_divisibility A (preSieveCutoff sieveDimension) e d f r short u v
    (sieveMarkedCoefficients_squarefree e (one_lt_of_M26_quarter_le hN) hd)
    (sieveMarkedCoefficients_squarefree e (one_lt_of_M26_quarter_le hN) hf) hr hs hm hc hclass
  rw [actualTypeIIRegion_polynomial_label, actualTypeIIRegion_quotient_label, houter, hshort, hcolumn]
  exact ⟨⟨hlabels.2.1, hlabels.1⟩, hlabels.2.2, hsfr⟩

end

end

end Erdos287.PairPrimeMoment
