import Erdos287.RootDistributionReduction.TypeIISupport
import Erdos287.RootDistributionReduction.PrefixFactorable

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions FactorableUpper AffineDivisorMean

/-- At fixed short factor, retain the combined modulus range and the exact
coprimality condition from squarefree convolution in the long coefficient. -/
def rootShortFactor (Q : Finset ℕ) (f : ArithmeticFunction ℂ) (short : ℕ) : ArithmeticFunction ℂ := by
  classical
  exact ⟨fun r ↦ if r * short ∈ Q ∧ r.Coprime short then f r else 0, by split_ifs; exact f.map_zero; rfl⟩

theorem rootShortFactor_norm (Q : Finset ℕ) (f : ArithmeticFunction ℂ) (short r : ℕ) :
    ‖rootShortFactor Q f short r‖ ≤ ‖f r‖ := by
  classical
  change ‖if r * short ∈ Q ∧ r.Coprime short then f r else 0‖ ≤ ‖f r‖
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (f r)

theorem rootShortFactor_support (Q : Finset ℕ) (f : ArithmeticFunction ℂ) (short r : ℕ)
    (hr : rootShortFactor Q f short r ≠ 0) : f r ≠ 0 ∧ r * short ∈ Q ∧ r.Coprime short := by
  classical
  change (if r * short ∈ Q ∧ r.Coprime short then f r else 0) ≠ 0 at hr
  split_ifs at hr with h
  · exact ⟨hr, h⟩
  · exact (hr rfl).elim

theorem weightedRemainder_squarefree_convolution_bounded (Q : Finset ℕ) (E : ℕ → ℂ)
    (f g : ArithmeticFunction ℂ) (X Y : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ X) (hg : ∀ short, g short ≠ 0 → (short : ℝ) ≤ Y) :
    weightedRemainder (Q.filter Squarefree) E (f * g) =
      ∑ short ∈ Icc 1 ⌊Y⌋₊, squarefreeArithmeticFactor g short *
        ∑ r ∈ Icc 1 ⌊X⌋₊, squarefreeArithmeticFactor (rootShortFactor Q f short) r * E (r * short) := by
  classical
  rw [weightedRemainder_convolution_eq_bounded f g _ E X Y hf hg, sum_comm]
  apply sum_congr rfl
  intro short hshort
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  change (if r * short ∈ Q.filter Squarefree then f r * g short * E (r * short) else 0) =
    (if Squarefree short then g short else 0) *
      ((if Squarefree r then (if r * short ∈ Q ∧ r.Coprime short then f r else 0) else 0) * E (r * short))
  simp only [mem_filter, Nat.squarefree_mul_iff]
  split_ifs <;> simp_all <;> ring

/-- The original retained λ_dλ_e CRT column before grouping its auxiliary
label. The independent long factor is outside the divisor-pair sum. -/
def rootCRTColumn {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short u v : ℕ) : ℂ := by
  classical
  exact ∑ r ∈ T,
    ((∑ d ∈ lam.support, ∑ h ∈ lam.support, if retainedCRTCondition A U e (r * short) (u * v) (d, h)
      then lam d * lam h else 0 : ℝ) : ℂ) * squarefreeArithmeticFactor f r

theorem rootCRTColumn_eq_label_sum {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short u v : ℕ) :
    rootCRTColumn A U e lam f T short u v =
      ∑ r ∈ T, ∑ aux ∈ retainedLabelCarrier lam.support, rootColumnCoefficient A U e lam f short u v aux r := by
  classical
  unfold rootCRTColumn
  apply sum_congr rfl
  intro r hr
  have hsum := retainedCRTLabelCoefficient_sum A U e lam (r * short) (u * v) (fun _ ↦ 1)
  simp only [mul_one] at hsum
  rw [← hsum, complex_finset_sum, sum_mul]
  rfl

theorem pair_label_sum_algebra (Q T : Finset ℕ) (C₁ C₂ : ℕ → ℕ → ℂ) :
    (∑ r ∈ T, ∑ q ∈ Q, C₁ q r) * star (∑ r ∈ T, ∑ q ∈ Q, C₂ q r) =
      ∑ d ∈ pairLabelCarrier Q T, C₁ (d (false, false)) (d (false, true)) *
        star (C₂ (d (true, false)) (d (true, true))) := by
  classical
  have h₁ : (∑ r ∈ T, ∑ q ∈ Q, C₁ q r) = ∑ p ∈ Q ×ˢ T, C₁ p.1 p.2 := by
    rw [sum_product, sum_comm]
  have h₂ : (∑ r ∈ T, ∑ q ∈ Q, C₂ q r) = ∑ p ∈ Q ×ˢ T, C₂ p.1 p.2 := by
    rw [sum_product, sum_comm]
  rw [h₁, h₂, star_sum, sum_mul_sum]
  conv_rhs => rw [pairLabelCarrier, sum_image twoColumnLabels_injective.injOn, sum_product]
  rfl

theorem rootCRTColumn_pair_eq_labels {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short u v₁ v₂ : ℕ) :
    rootCRTColumn A U e lam f T short u v₁ * star (rootCRTColumn A U e lam f T short u v₂) =
      ∑ d ∈ pairLabelCarrier (retainedLabelCarrier lam.support) T,
        rootPairLabelCoefficient A U e lam f short u v₁ v₂ d := by
  rw [rootCRTColumn_eq_label_sum, rootCRTColumn_eq_label_sum]
  exact pair_label_sum_algebra (retainedLabelCarrier lam.support) T
    (fun q r ↦ rootColumnCoefficient A U e lam f short u v₁ q r)
    (fun q r ↦ rootColumnCoefficient A U e lam f short u v₂ q r)

def scaledRootCRTColumn {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (outer short v : ℕ) : ℂ := by
  classical
  exact if A.primeSlopes (e (.inl 1)) ∣ outer then
    rootCRTColumn A U e lam f T short (outer / A.primeSlopes (e (.inl 1))) v else 0

theorem scaledRootCRTColumn_pair_eq_labels {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (z : Index) :
    scaledRootCRTColumn A U e lam f T z.1 z.2.1 z.2.2.1 *
      star (scaledRootCRTColumn A U e lam f T z.1 z.2.1 z.2.2.2) =
      ∑ d ∈ pairLabelCarrier (retainedLabelCarrier lam.support) T,
        scaledRootPairLabelCoefficient A U e lam f z d := by
  classical
  unfold scaledRootCRTColumn scaledRootPairLabelCoefficient
  by_cases hdiv : A.primeSlopes (e (.inl 1)) ∣ z.1
  · simp only [hdiv, ite_true]
    exact rootCRTColumn_pair_eq_labels A U e lam f T _ _ _ _
  · simp only [hdiv, ite_false, star_zero, zero_mul, sum_const_zero]

theorem complex_sum_domain {ι : Type*} (R : Region ι) (F : Index → ℂ) :
    (∑ z ∈ R.domain, F z) =
      ∑ u ∈ Icc 1 R.uMax, ∑ short ∈ R.moduli,
        ∑ v₁ ∈ R.progression false u short, ∑ v₂ ∈ R.progression true u short,
          F ⟨u, short, v₁, v₂⟩ := by
  simp only [Region.domain, sum_sigma]

/-- Exact dispersion expansion, retaining both original product-window
prefixes through the chosen independent column function. -/
theorem domain_column_product_eq_rows {ι : Type*} (R : Region ι)
    (β : ℕ → ℂ) (C : ℕ → ℕ → ℕ → ℂ) :
    (∑ z ∈ R.domain,
      (β z.2.2.1 * star (β z.2.2.2)) * (C z.1 z.2.1 z.2.2.1 * star (C z.1 z.2.1 z.2.2.2))) =
      ∑ outer ∈ Icc 1 R.uMax, ∑ short ∈ R.moduli,
        (∑ v ∈ R.progression false outer short, β v * C outer short v) *
          star (∑ v ∈ R.progression true outer short, β v * C outer short v) := by
  classical
  rw [complex_sum_domain]
  apply sum_congr rfl
  intro outer houter
  apply sum_congr rfl
  intro short hshort
  rw [star_sum, sum_mul_sum]
  simp only [star_mul]
  apply sum_congr rfl
  intro v₁ hv₁
  apply sum_congr rfl
  intro v₂ hv₂
  ring

 theorem domain_window_column_product_eq_rows {ι : Type*} (R : Region ι)
    (β : ℕ → ℂ) (C : ℕ → ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℂ)
    (P : ℕ → ℕ → Prop) [∀ u v, Decidable (P u v)] :
    (∑ z ∈ R.domain.filter (fun z ↦ P z.1 z.2.2.1 ∧ P z.1 z.2.2.2),
      w z.1 z.2.1 * (β z.2.2.1 * star (β z.2.2.2)) *
        (C z.1 z.2.1 z.2.2.1 * star (C z.1 z.2.1 z.2.2.2))) =
      ∑ outer ∈ Icc 1 R.uMax, ∑ short ∈ R.moduli,
        w outer short * ((∑ v ∈ R.progression false outer short, if P outer v then β v * C outer short v else 0) *
          star (∑ v ∈ R.progression true outer short, if P outer v then β v * C outer short v else 0)) := by
  classical
  rw [sum_filter, complex_sum_domain]
  apply sum_congr rfl
  intro outer houter
  apply sum_congr rfl
  intro short hshort
  rw [star_sum, sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro v₁ hv₁
  apply sum_congr rfl
  intro v₂ hv₂
  by_cases h₁ : P outer v₁ <;> by_cases h₂ : P outer v₂ <;>
    simp only [h₁, h₂, and_self, false_and, and_false, ite_true, ite_false, star_zero, star_mul, mul_zero, zero_mul] <;> ring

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
local notation "lam" => sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)
local notation "C" => sieveTypeIILabelCoefficient A e N (one_lt_of_M26_quarter_le hN)

/-- Exact squared-row expansion of the original retained λ_dλ_e CRT sum
onto the full B5 domain and its genuine four squarefree divisor labels. -/
theorem actualTypeIIRegion_windowed_dispersion (f : ℕ → ArithmeticFunction ℂ) (X : ℝ)
    (hf : ∀ short r, f short r ≠ 0 → (r : ℝ) ≤ X) (β : ℕ → ℂ) (w : ℕ → ℕ → ℂ)
    (P : ℕ → ℕ → Prop) [∀ u v, Decidable (P u v)] :
    (∑ z ∈ (R).domain.filter (fun z ↦ P z.1 z.2.2.1 ∧ P z.1 z.2.2.2),
      w z.1 z.2.1 * (β z.2.2.1 * star (β z.2.2.2)) *
        ∑ d ∈ squarefreeLabelTuples ((R).labelValue z), C (f z.2.1) z d) =
      ∑ outer ∈ Icc 1 (R).uMax, ∑ short ∈ (R).moduli,
        let row := ∑ v ∈ (R).progression false outer short,
          if P outer v then β v * scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam
            (f short) (Icc 1 ⌊X⌋₊) outer short v else 0
        w outer short * (row * star row) := by
  classical
  have hpair (z : Index) (hz : z ∈ (R).domain) :
      (∑ d ∈ squarefreeLabelTuples ((R).labelValue z), C (f z.2.1) z d) =
        scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam (f z.2.1) (Icc 1 ⌊X⌋₊) z.1 z.2.1 z.2.2.1 *
          star (scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam (f z.2.1) (Icc 1 ⌊X⌋₊) z.1 z.2.1 z.2.2.2) := by
    unfold sieveTypeIILabelCoefficient
    rw [← actualTypeIIRegion_sum_squarefree_labels A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
      (f z.2.1) X (hf z.2.1) hz]
    exact (scaledRootCRTColumn_pair_eq_labels A _ e lam (f z.2.1) (Icc 1 ⌊X⌋₊) z).symm
  calc
    _ = ∑ z ∈ (R).domain.filter (fun z ↦ P z.1 z.2.2.1 ∧ P z.1 z.2.2.2),
        w z.1 z.2.1 * (β z.2.2.1 * star (β z.2.2.2)) *
          (scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam (f z.2.1) (Icc 1 ⌊X⌋₊) z.1 z.2.1 z.2.2.1 *
            star (scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam (f z.2.1) (Icc 1 ⌊X⌋₊) z.1 z.2.1 z.2.2.2)) := by
      apply sum_congr rfl
      intro z hz
      rw [hpair z (mem_filter.mp hz).1]
    _ = _ := by
      have hprog : ∀ outer short, (R).progression true outer short = (R).progression false outer short := fun _ _ ↦ rfl
      simpa only [hprog] using domain_window_column_product_eq_rows (R) β
        (fun outer short v ↦ scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam (f short) (Icc 1 ⌊X⌋₊) outer short v) w P

/-- The physical HB product-box coefficients, the true original product
window, the two WF factors and the actual λ tuples in one finite identity. -/
theorem actualHBTypeIIDispersion (f g : ArithmeticFunction ℂ) (X : ℝ)
    (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ X) (Q : Finset ℕ) (L t block j : ℕ) (σ : ℝ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) :
    let β := fun v ↦ (dyadicArithmeticFactor
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) a v : ℂ)
    let w := fun outer short ↦ ((‖(dyadicArithmeticFactor
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) c
        (outer / A.primeSlopes (e (.inl 1))) : ℂ)‖ ^ 2 * ‖squarefreeArithmeticFactor g short‖ ^ 2 : ℝ) : ℂ)
    let P := fun outer v ↦ (outer / A.primeSlopes (e (.inl 1))) * v ∈
      dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block
    (∑ z ∈ (R).domain.filter (fun z ↦ P z.1 z.2.2.1 ∧ P z.1 z.2.2.2),
      w z.1 z.2.1 * (β z.2.2.1 * star (β z.2.2.2)) *
        ∑ d ∈ squarefreeLabelTuples ((R).labelValue z), C (rootShortFactor Q f z.2.1) z d) =
      ∑ outer ∈ Icc 1 (R).uMax, ∑ short ∈ (R).moduli,
        let row := ∑ v ∈ (R).progression false outer short,
          if P outer v then β v * scaledRootCRTColumn A (preSieveCutoff sieveDimension) e lam
            (rootShortFactor Q f short) (Icc 1 ⌊X⌋₊) outer short v else 0
        w outer short * (row * star row) := by
  classical
  exact actualTypeIIRegion_windowed_dispersion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    (fun short ↦ rootShortFactor Q f short) X
    (fun short r hr ↦ hf r (rootShortFactor_support Q f short r hr).1)
    (fun v ↦ (dyadicArithmeticFactor
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) a v : ℂ))
    (fun outer short ↦ ((‖(dyadicArithmeticFactor
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) c
        (outer / A.primeSlopes (e (.inl 1))) : ℂ)‖ ^ 2 * ‖squarefreeArithmeticFactor g short‖ ^ 2 : ℝ) : ℂ))
    (fun outer v ↦ (outer / A.primeSlopes (e (.inl 1))) * v ∈
      dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block)

end

end

end Erdos287.PairPrimeMoment
