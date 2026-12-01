import Erdos287.RootDistributionReduction.TypeIICoefficients
import Erdos287.RootDistributionReduction.TypeIIGeometry

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions AffineDivisorMean

theorem rootColumnCoefficient_support {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hc : rootColumnCoefficient A U e lam f short u v aux r ≠ 0) :
    (retainedCRTLabelFiber A U e lam.support (r * short) (u * v) aux).Nonempty ∧
      Squarefree r ∧ f r ≠ 0 := by
  have hne := mul_ne_zero_iff.mp hc
  have hcoef : retainedCRTLabelCoefficient A U e lam (r * short) (u * v) aux ≠ 0 :=
    Complex.ofReal_ne_zero.mp hne.1
  obtain ⟨p, hp, hterm⟩ := exists_ne_zero_of_sum_ne_zero hcoef
  exact ⟨⟨p, hp⟩, squarefreeArithmeticFactor_support f hne.2⟩

theorem rootColumnCoefficient_aux_mem {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hc : rootColumnCoefficient A U e lam f short u v aux r ≠ 0) :
    aux ∈ retainedLabelCarrier lam.support := by
  classical
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e lam f short u v aux r hc).1
  have h := mem_filter.mp hp
  exact mem_image.mpr ⟨p, h.1, h.2.1⟩

theorem rootPairLabelCoefficient_support {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v₁ v₂ : ℕ) (d : LabelRole → ℕ)
    (hc : rootPairLabelCoefficient A U e lam f short u v₁ v₂ d ≠ 0) :
    rootColumnCoefficient A U e lam f short u v₁ (d (false, false)) (d (false, true)) ≠ 0 ∧
      rootColumnCoefficient A U e lam f short u v₂ (d (true, false)) (d (true, true)) ≠ 0 := by
  have hne := mul_ne_zero_iff.mp hc
  refine ⟨hne.1, fun hh ↦ ?_⟩
  apply hne.2
  rw [hh, star_zero]

theorem scaledRootPairLabelCoefficient_support {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (z : Index) (d : LabelRole → ℕ)
    (hc : scaledRootPairLabelCoefficient A U e lam f z d ≠ 0) :
    A.primeSlopes (e (.inl 1)) ∣ z.1 ∧
      rootPairLabelCoefficient A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.1 z.2.2.2 d ≠ 0 := by
  classical
  rw [scaledRootPairLabelCoefficient] at hc
  split_ifs at hc with hdiv
  · exact ⟨hdiv, hc⟩
  · exact (hc rfl).elim

def pairLabelCarrier (Q T : Finset ℕ) : Finset (LabelRole → ℕ) := by
  classical
  exact ((Q ×ˢ T) ×ˢ (Q ×ˢ T)).image fun p ↦ twoColumnLabels p.1.1 p.1.2 p.2.1 p.2.2

theorem mem_pairLabelCarrier (Q T : Finset ℕ) (d : LabelRole → ℕ) :
    d ∈ pairLabelCarrier Q T ↔
      d (false, false) ∈ Q ∧ d (false, true) ∈ T ∧
      d (true, false) ∈ Q ∧ d (true, true) ∈ T := by
  classical
  constructor
  · intro hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    simpa only [mem_product, twoColumnLabels, Bool.false_eq_true, ite_false, ite_true, and_assoc] using hp
  · intro hd
    apply mem_image.mpr
    refine ⟨((d (false, false), d (false, true)), (d (true, false), d (true, true))), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hd.1, hd.2.1⟩, mem_product.mpr ⟨hd.2.2.1, hd.2.2.2⟩⟩
    · funext ⟨col, quo⟩
      cases col <;> cases quo <;> rfl

theorem twoColumnLabels_injective : Function.Injective
    (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ twoColumnLabels p.1.1 p.1.2 p.2.1 p.2.2) := by
  intro p q he
  apply Prod.ext <;> apply Prod.ext
  · exact congrFun he (false, false)
  · exact congrFun he (false, true)
  · exact congrFun he (true, false)
  · exact congrFun he (true, true)

theorem pairLabelCarrier_sum (Q T : Finset ℕ) (c : (LabelRole → ℕ) → ℂ) :
    (∑ d ∈ pairLabelCarrier Q T, c d) =
      ∑ q₁ ∈ Q, ∑ r₁ ∈ T, ∑ q₂ ∈ Q, ∑ r₂ ∈ T, c (twoColumnLabels q₁ r₁ q₂ r₂) := by
  classical
  rw [pairLabelCarrier, sum_image twoColumnLabels_injective.injOn]
  simp only [sum_product]

theorem scaledRootPairLabelCoefficient_mem_carrier {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (X : ℝ) (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ X) (z : Index) (d : LabelRole → ℕ)
    (hc : scaledRootPairLabelCoefficient A U e lam f z d ≠ 0) :
    d ∈ pairLabelCarrier (retainedLabelCarrier lam.support) (Icc 1 ⌊X⌋₊) := by
  have hpair := (scaledRootPairLabelCoefficient_support A U e lam f z d hc).2
  have hcol := rootPairLabelCoefficient_support A U e lam f _ _ _ _ d hpair
  have h₁ := rootColumnCoefficient_support A U e lam f _ _ _ _ _ hcol.1
  have h₂ := rootColumnCoefficient_support A U e lam f _ _ _ _ _ hcol.2
  apply (mem_pairLabelCarrier _ _ d).mpr
  exact ⟨rootColumnCoefficient_aux_mem A U e lam f _ _ _ _ _ hcol.1,
    mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₁.2.1.ne_zero, Nat.le_floor (hf _ h₁.2.2)⟩,
    rootColumnCoefficient_aux_mem A U e lam f _ _ _ _ _ hcol.2,
    mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₂.2.1.ne_zero, Nat.le_floor (hf _ h₂.2.2)⟩⟩

theorem finite_sum_eq_of_support {α : Type*} (S T : Finset α) (c : α → ℂ)
    (hS : ∀ d, c d ≠ 0 → d ∈ S) (hT : ∀ d, c d ≠ 0 → d ∈ T) :
    ∑ d ∈ S, c d = ∑ d ∈ T, c d := by
  classical
  calc
    _ = ∑ d ∈ S ∪ T, c d := sum_subset subset_union_left (fun d hd hnot ↦ by
      by_contra hne
      exact hnot (hS d hne))
    _ = _ := (sum_subset subset_union_right (fun d hd hnot ↦ by
      by_contra hne
      exact hnot (hT d hne))).symm

theorem region_short_pos {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) : 0 < z.2.1 :=
  R.sMin_pos.trans_le (mem_Icc.mp (mem_filter.mp (R.column_mem hz false).2.1).1).1

 theorem region_scaled_column_product_pos {ι : Type*} (R : Region ι) {z : Index}
    (hz : z ∈ R.domain) (B : ℕ) (hdiv : B ∣ z.1) (col : Bool) :
    1 ≤ (z.1 / B) * z.column col := by
  have hu : 0 < z.1 / B := by
    have heq := Nat.mul_div_cancel' hdiv
    by_contra hh
    have hzero := Nat.eq_zero_of_not_pos hh
    rw [hzero, mul_zero] at heq
    exact (region_column_pos R hz false).1.ne' heq.symm
  exact Nat.mul_pos hu (region_column_pos R hz col).2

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

theorem actualTypeIIRegion_column_coefficient_support (f : ArithmeticFunction ℂ) {z : Index}
    (hz : z ∈ (R).domain) (col : Bool) (u v aux r : ℕ)
    (houter : z.1 = A.primeSlopes (e (.inl 1)) * u) (hcolumn : z.column col = v)
    (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z.2.1 u v aux r ≠ 0) :
    (aux ∣ (R).labelValue z (col, false) ∧ Squarefree aux) ∧
      (r ∣ (R).labelValue z (col, true) ∧ Squarefree r) := by
  have hsupport := rootColumnCoefficient_support A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z.2.1 u v aux r hc
  obtain ⟨p, hp⟩ := hsupport.1
  have hpair := mem_filter.mp hp
  have hS := mem_product.mp hpair.1
  have hlabels := actualTypeIIRegion_class_labels A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    z col r z.2.1 u v houter rfl hcolumn p.1 p.2 hS.1 hS.2
    (Nat.pos_of_ne_zero hsupport.2.1.ne_zero) (region_short_pos (R) hz) hm hsupport.2.1
    hpair.2.2.1 hpair.2.2.2
  rw [hpair.2.1] at hlabels
  exact hlabels

theorem actualTypeIIRegion_scaled_label_support (f : ArithmeticFunction ℂ) {z : Index}
    (hz : z ∈ (R).domain) (d : LabelRole → ℕ)
    (hc : scaledRootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z d ≠ 0) :
    d ∈ squarefreeLabelTuples ((R).labelValue z) := by
  have hsupport := scaledRootPairLabelCoefficient_support A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z d hc
  have hcol := rootPairLabelCoefficient_support A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f _ _ _ _ d hsupport.2
  have houter : z.1 = A.primeSlopes (e (.inl 1)) * (z.1 / A.primeSlopes (e (.inl 1))) :=
    (Nat.mul_div_cancel' hsupport.1).symm
  have h₁ := actualTypeIIRegion_column_coefficient_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz false
    _ _ (d (false, false)) (d (false, true)) houter rfl
    (region_scaled_column_product_pos (R) hz _ hsupport.1 false) hcol.1
  have h₂ := actualTypeIIRegion_column_coefficient_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz true
    _ _ (d (true, false)) (d (true, true)) houter rfl
    (region_scaled_column_product_pos (R) hz _ hsupport.1 true) hcol.2
  have heq : twoColumnLabels (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) = d := by
    funext ⟨col, quo⟩
    cases col <;> cases quo <;> rfl
  rw [← heq]
  exact twoColumnLabels_mem (R) hz _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2

/-- The actual finite CRT coefficient sum extends exactly to the full B5
squarefree polynomial/quotient divisor-label domain. -/
theorem actualTypeIIRegion_sum_squarefree_labels (f : ArithmeticFunction ℂ) (X : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ X) {z : Index} (hz : z ∈ (R).domain) :
    (∑ d ∈ pairLabelCarrier
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) (Icc 1 ⌊X⌋₊),
      scaledRootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z d) =
      ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
        scaledRootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f z d := by
  apply finite_sum_eq_of_support
  · intro d hd
    exact scaledRootPairLabelCoefficient_mem_carrier A _ e _ f X hf z d hd
  · intro d hd
    exact actualTypeIIRegion_scaled_label_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hz d hd

end

end

end Erdos287.PairPrimeMoment
