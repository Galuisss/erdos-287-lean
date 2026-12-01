import Erdos287.RootDistributionReduction.TypeIISupport
import Erdos287.TypeIIDeletions.OmegaLabels
import Erdos287.TypeIIDeletions.DiagonalDecay
import Erdos287.TypeIIDeletions.GcdDecay
import Erdos287.TypeIIDeletions.CrossQuotientLabels
import Erdos287.TypeIIDeletions.CrossRootLabels
import Erdos287.TypeIIDeletions.QuotientOverlapLabels
import Erdos287.TypeIIDeletions.AffineQuotientLabels
import Erdos287.TypeIIDeletions.RemainingOverlapLabels
import Erdos287.RootDistributionReduction.TypeIIFixedArithmetic

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions AffineDivisorMean

theorem label_coefficient_weight {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (J : ℕ) (c : (LabelRole → ℕ) → ℂ)
    (hc : ∀ d ∈ squarefreeLabelTuples (R.labelValue z), ‖c d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ J) :
    (∑ d ∈ squarefreeLabelTuples (R.labelValue z), ‖c d‖ * R.indexWeight z) ≤
      R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (R.exponent + J + 1) := by
  have hmass := subtuple_coefficient_sum (R.labelValue z) J (squarefreeLabelTuples (R.labelValue z))
    (Subset.refl _) c hc
  have hbase := hmass.trans (pow_le_pow_left₀ (prod_nonneg (fun _ _ ↦ Nat.cast_nonneg _))
    (R.label_divisor_product_le_baseWeight hz) (J + 1))
  rw [← sum_mul]
  calc
    _ ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 1) * R.indexWeight z :=
      mul_le_mul_of_nonneg_right hbase (R.weight_nonneg _ _ _ _)
    _ = _ := by
      unfold Region.indexWeight Region.weight
      rw [← pow_add]
      congr 1
      omega

theorem diagonal_label_coefficients {ι : Type*} (R : Region ι) (J : ℕ)
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.diagonal, ∑ d ∈ squarefreeLabelTuples (R.labelValue z), ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let R' : Region ι := { R with exponent := R.exponent + J + 1, exponent_bound := hbudget }
  calc
    _ ≤ ∑ z ∈ R.diagonal, R'.indexWeight z := by
      apply sum_le_sum
      intro z hz
      exact label_coefficient_weight R (mem_filter.mp hz).1 J (c z) (hc z (mem_filter.mp hz).1)
    _ ≤ _ := R'.diagonal_weight_bound

theorem largeGcd_label_coefficients {ι : Type*} (R : Region ι) (J : ℕ)
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.largeGcd w, ∑ d ∈ squarefreeLabelTuples (R.labelValue z), ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let R' : Region ι := { R with exponent := R.exponent + J + 1, exponent_bound := hbudget }
  calc
    _ ≤ ∑ z ∈ R.largeGcd w, R'.indexWeight z := by
      apply sum_le_sum
      intro z hz
      exact label_coefficient_weight R (mem_filter.mp hz).1 J (c z) (hc z (mem_filter.mp hz).1)
    _ ≤ _ := R'.largeGcd_weight_bound hw

theorem squarefree_labels_divisor (N : LabelRole → ℕ) (d : LabelRole → ℕ)
    (hd : d ∈ squarefreeLabelTuples N) (role : LabelRole) : d role ∣ N role ∧ Squarefree (d role) := by
  classical
  have hh := Fintype.mem_piFinset.mp hd role
  have hs := mem_filter.mp hh
  exact ⟨(Nat.mem_divisors.mp hs.1).1, hs.2⟩

private theorem typeIILabel_moment_budget_of_exp {e : ℕ} (he : 60 ≤ e) :
    2 * (rootControlExponent + typeIILabelExponent + 1) ≤ 26 * 2 ^ e := by
  have hs : 2 * (rootControlExponent + typeIILabelExponent + 1) ≤ 26 * 2 ^ 60 := by
    norm_num [rootControlExponent, typeIILabelExponent]
  exact hs.trans (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 0 < 2) he))

private theorem typeIILabel_overlap_budget_of_exp {e : ℕ} (he : 60 ≤ e) :
    2 * (rootControlExponent + typeIILabelExponent + 1) + 1 ≤ 26 * 2 ^ e := by
  have hs : 2 * (rootControlExponent + typeIILabelExponent + 1) + 1 ≤ 26 * 2 ^ 60 := by
    norm_num [rootControlExponent, typeIILabelExponent]
  exact hs.trans (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 0 < 2) he))

attribute [local irreducible] sieveDimension M26

theorem typeIILabel_moment_budget :
    2 * (rootControlExponent + typeIILabelExponent + 1) ≤ sieveDimension := by
  delta sieveDimension
  exact typeIILabel_moment_budget_of_exp (by decide : 60 ≤ 16000000)

theorem typeIILabel_overlap_budget :
    2 * (rootControlExponent + typeIILabelExponent + 1) + 1 ≤ sieveDimension := by
  delta sieveDimension
  exact typeIILabel_overlap_budget_of_exp (by decide : 60 ≤ 16000000)

theorem typeIILabel_omega_budget : rootControlExponent + typeIILabelExponent + 3 ≤ sieveDimension := by
  exact (by norm_num [rootControlExponent, typeIILabelExponent] :
    rootControlExponent + typeIILabelExponent + 3 ≤ 2 * (rootControlExponent + typeIILabelExponent + 1)).trans
      typeIILabel_moment_budget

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
local notation "C" => sieveTypeIILabelCoefficient A e N (one_lt_of_M26_quarter_le hN)

theorem actualTypeIIRegion_large_omega_coefficients (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ z ∈ (R).domain, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue z)).filter
      (fun d ↦ ∃ role, (Real.log N) ^ (1 / 3 : ℝ) < (omega (d role) : ℝ)),
      ‖C f z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  (R).large_omega_four_labels_M26 typeIILabelExponent (fun z ↦ squarefreeLabelTuples ((R).labelValue z))
    (fun z hz ↦ Subset.refl _) (C f)
    (fun z hz d hd ↦ sieveTypeIILabelCoefficient_norm A e N _ f (R) hz d hf) typeIILabel_omega_budget

theorem actualTypeIIRegion_diagonal_coefficients (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ z ∈ (R).diagonal, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      ‖C f z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  diagonal_label_coefficients (R) typeIILabelExponent (C f)
    (fun z hz d hd ↦ sieveTypeIILabelCoefficient_norm A e N _ f (R) hz d hf) typeIILabel_moment_budget

theorem actualTypeIIRegion_largeGcd_coefficients (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {w : ℝ}
    (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ (R).largeGcd w, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      ‖C f z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  largeGcd_label_coefficients (R) typeIILabelExponent (C f)
    (fun z hz d hd ↦ sieveTypeIILabelCoefficient_norm A e N _ f (R) hz d hf) typeIILabel_moment_budget hw

theorem actualTypeIIRegion_large_omega_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ z ∈ (R).domain, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue z)).filter
      (fun d ↦ ∃ role, (Real.log N) ^ (1 / 3 : ℝ) < (omega (d role) : ℝ)),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  (R).large_omega_four_labels_M26 typeIILabelExponent (fun z ↦ squarefreeLabelTuples ((R).labelValue z))
    (fun _ _ ↦ Subset.refl _) (fun z d ↦ C (f z.2.1) z d)
    (fun z hz d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)) typeIILabel_omega_budget

theorem actualTypeIIRegion_diagonal_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ z ∈ (R).diagonal, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  diagonal_label_coefficients (R) typeIILabelExponent (fun z d ↦ C (f z.2.1) z d)
    (fun z hz d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)) typeIILabel_moment_budget

theorem actualTypeIIRegion_largeGcd_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {w : ℝ}
    (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ (R).largeGcd w, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  largeGcd_label_coefficients (R) typeIILabelExponent (fun z d ↦ C (f z.2.1) z d)
    (fun z hz d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)) typeIILabel_moment_budget hw

theorem actualTypeIIRegion_crossQuotient_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {w : ℝ}
    (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue z)).filter (crossQuotientLabelBad (R) w z),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  (R).crossQuotient_label_sum_M26 typeIILabelExponent (fun z ↦ squarefreeLabelTuples ((R).labelValue z))
    (fun z _ d hd role ↦ squarefree_labels_divisor _ d hd role) (fun z d ↦ C (f z.2.1) z d)
    (fun z hz d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)) hw hgeom typeIILabel_moment_budget

theorem actualTypeIIRegion_crossRoot_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {w : ℝ}
    (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue z)).filter (crossRootLabelBad (R) w z),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  (R).crossRoot_label_sum_M26 typeIILabelExponent (fun z ↦ squarefreeLabelTuples ((R).labelValue z))
    (fun z _ d hd role ↦ squarefree_labels_divisor _ d hd role) (fun z d ↦ C (f z.2.1) z d)
    (fun z hz d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)) hw hgeom typeIILabel_moment_budget

local notation "E" => affineOverlapDivisors (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) N
local notation "Y" => Real.exp ((Real.log N) ^ (1 / 16 : ℝ))

private theorem actual_overlap_fixed_parameters :
    (∀ q ∈ E, Squarefree q) ∧ (∀ q ∈ E, Y < (q : ℝ)) ∧
      (∀ q ∈ E, ∀ l ∈ (R).factors, ((R).slope l).Coprime q ∧ ((R).intercept l).natAbs.Coprime q ∧
        ((((R).slope l : ℤ) * (R).root + (R).intercept l).natAbs).Coprime q) := by
  classical
  refine ⟨fun q hq ↦ (mem_filter.mp hq).2.1, fun q hq ↦ (mem_filter.mp hq).2.2.2, ?_⟩
  intro q hq l hl
  exact retained_fixed_factors_coprime A (preSieveCutoff sieveDimension) e (mem_filter.mp hq).2.2.1 l

theorem actualTypeIIRegion_quotientOverlap_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ t ∈ (R).overlapEnumeration Y, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue t.2)).filter
      (fun d ↦ t.1 ∣ d (false, true) ∧ t.1 ∣ d (true, true)),
      ‖C (f t.2.2.1) t.2 d‖ * (R).indexWeight t.2) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
  (R).quotientOverlap_label_sum_M26 typeIILabelExponent (le_refl Y)
    (fun t ↦ squarefreeLabelTuples ((R).labelValue t.2))
    (fun t _ d hd role ↦ squarefree_labels_divisor _ d hd role) (fun t d ↦ C (f t.2.2.1) t.2 d)
    (fun t ht d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f t.2.2.1) (R)
      (mem_filter.mp (mem_sigma.mp ht).2).1 d (hf t.2.2.1)) typeIILabel_overlap_budget

theorem actualTypeIIRegion_affineQuotient_coefficient_family (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ t ∈ (R).affineQuotientEnumeration E, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue t.2)).filter
      (fun d ↦ t.1 ∣ d (false, false) ∧ t.1 ∣ d (true, true)),
      ‖C (f t.2.2.1) t.2 d‖ * (R).indexWeight t.2) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hdata := actual_overlap_fixed_parameters A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
  exact (R).affineQuotient_label_sum_M26 E (affineOverlapDivisors_subset _ (one_lt_of_M26_quarter_le hN).le)
    (le_refl Y) hdata.2.1 hdata.1 (fun q hq l hl ↦ (hdata.2.2 q hq l hl).1)
    (fun q hq l hl ↦ (hdata.2.2 q hq l hl).2.1) (fun q hq l hl ↦ (hdata.2.2 q hq l hl).2.2)
    (actual_affine_overlap_geometry A e hD N hN c a b hS8 hVM hSV hsep hprod hVj hVlo hcross)
    typeIILabelExponent (fun t ↦ squarefreeLabelTuples ((R).labelValue t.2))
    (fun t _ d hd role ↦ squarefree_labels_divisor _ d hd role) (fun t d ↦ C (f t.2.2.1) t.2 d)
    (fun t ht d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f t.2.2.1) (R)
      (mem_filter.mp (mem_sigma.mp ht).2).1 d (hf t.2.2.1)) typeIILabel_overlap_budget

theorem actualTypeIIRegion_remainingOverlap_coefficient_family (qq : Bool) (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ t ∈ (R).labelOverlapEnumeration (remainingOverlapRole qq) (true, false) E,
      ∑ d ∈ (squarefreeLabelTuples ((R).labelValue t.2)).filter
        (fun d ↦ t.1 ∣ d (remainingOverlapRole qq) ∧ t.1 ∣ d (true, false)),
      ‖C (f t.2.2.1) t.2 d‖ * (R).indexWeight t.2) ≤
        (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hdata := actual_overlap_fixed_parameters A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
  exact (R).remainingOverlap_label_sum_M26 qq E (affineOverlapDivisors_subset _ (one_lt_of_M26_quarter_le hN).le)
    (le_refl Y) hdata.2.1 hdata.1 (fun q hq l hl ↦ (hdata.2.2 q hq l hl).1)
    (fun q hq l hl ↦ (hdata.2.2 q hq l hl).2.1) (fun q hq l hl ↦ (hdata.2.2 q hq l hl).2.2)
    (actual_affine_overlap_geometry A e hD N hN c a b hS8 hVM hSV hsep hprod hVj hVlo hcross)
    typeIILabelExponent (fun t ↦ squarefreeLabelTuples ((R).labelValue t.2))
    (fun t _ d hd role ↦ squarefree_labels_divisor _ d hd role) (fun t d ↦ C (f t.2.2.1) t.2 d)
    (fun t ht d _ ↦ sieveTypeIILabelCoefficient_norm A e N _ (f t.2.2.1) (R)
      (mem_filter.mp (mem_sigma.mp ht).2).1 d (hf t.2.2.1)) typeIILabel_overlap_budget

end

end

end Erdos287.PairPrimeMoment
