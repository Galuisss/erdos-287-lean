import Erdos287.ClassicalDI.Dispersion.LabelSupport
import Erdos287.RootDistributionReduction.CanonicalUnitCenter

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ}

def actualRetainedLabelWindow (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux L R : ℕ) : ℝ :=
  retainedLabelMangoldtWindow A preCutoff e (SieveModel.markedCoefficients e N hN) q aux L R

theorem retainedCRTLabelCoefficient_good (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q m aux : ℕ) (hm : 1 ≤ m)
    (hc : retainedCRTLabelCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) q m aux ≠ 0) :
    poissonLabelGood A e N 1 aux q := by
  have hc' : rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) 1 q 1 m aux 1 ≠ 0 := by
    rw [← retainedCRTLabelCoefficient_as_column]
    exact Complex.ofReal_ne_zero.mpr hc
  simpa only [poissonLabelGood, mul_one, one_mul] using rootColumnCoefficient_label_good A e hN 1 q 1 m aux 1
    (by simpa only [one_mul] using hm) hc'

theorem actualRetainedLabelWindow_eq_zero_of_bad (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q aux L R : ℕ)
    (hbad : ¬poissonLabelGood A e N 1 aux q) : actualRetainedLabelWindow A e N hN q aux L R = 0 := by
  unfold actualRetainedLabelWindow retainedLabelMangoldtWindow
  apply sum_eq_zero
  intro m hm
  have hz : retainedCRTLabelCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) q m aux = 0 := by
    by_contra hc
    exact hbad (retainedCRTLabelCoefficient_good A e hN q m aux
      (Nat.zero_le L |>.trans_lt (mem_Ioc.mp hm).1) hc)
  rw [hz, mul_zero]

def actualCanonicalRootDensity (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux : ℕ) : ℝ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    retainedCanonicalDensity A preCutoff e (SieveModel.markedCoefficients e N hN) aux q h.2.1 else 0

def actualCanonicalPsiWindow (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    canonicalRootClassPsiWindow A preCutoff e (SieveModel.markedCoefficients e N hN) aux q
      h.2.1 (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1) L R
  else 0

theorem actualRetainedLabelWindow_centered (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q aux L R : ℕ) :
    actualRetainedLabelWindow A e N hN q aux L R =
      actualCanonicalPsiWindow A e N hN q aux L R + ((R : ℝ) - L) * actualCanonicalRootDensity A e N hN q aux := by
  classical
  by_cases h : poissonLabelGood A e N 1 aux q
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    rw [actualCanonicalPsiWindow, dite_eq_left h, actualCanonicalRootDensity, dite_eq_left h]
    exact retainedLabelMangoldtWindow_centered A preCutoff e _ q aux L R h.2.1
      (Nat.pos_of_ne_zero h.1.ne_zero) (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1)
      (by simpa only [mul_one] using h.2.2.2.2.2)
  · rw [actualRetainedLabelWindow_eq_zero_of_bad A e hN q aux L R h,
      actualCanonicalPsiWindow, dite_eq_right h, actualCanonicalRootDensity, dite_eq_right h, mul_zero, add_zero]

def actualCanonicalUnitRootWindow (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    canonicalUnitRootWindow A preCutoff e (SieveModel.markedCoefficients e N hN) aux q
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.1 (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1) L R
  else 0

def actualCanonicalPrincipalRootWindow (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q aux L R : ℕ) : ℝ := by
  classical
  exact if h : poissonLabelGood A e N 1 aux q then
    canonicalPrincipalRootWindow A preCutoff e (SieveModel.markedCoefficients e N hN) aux q h.2.1 L R else 0

theorem actualCanonicalPsiWindow_unit_center (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q aux L R : ℕ) :
    actualCanonicalPsiWindow A e N hN q aux L R =
      actualCanonicalUnitRootWindow A e N hN q aux L R + actualCanonicalPrincipalRootWindow A e N hN q aux L R := by
  classical
  unfold actualCanonicalPsiWindow actualCanonicalUnitRootWindow actualCanonicalPrincipalRootWindow
  split_ifs with h
  · letI : NeZero q := ⟨(show 0 < q by simpa only [mul_one] using h.2.2.2.1).ne'⟩
    exact canonicalRootClassPsiWindow_unit_center A preCutoff e _ aux q
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.1 (by simpa only [mul_one, SieveModel.modulus] using h.2.2.2.2.1) L R
  · exact (zero_add 0).symm

def retainedDivisorPrimePrefix (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L q t : ℕ) : ℂ :=
  ∑ d ∈ (SieveModel.markedCoefficients e N hN).support,
  ∑ f ∈ (SieveModel.markedCoefficients e N hN).support,
    (SieveModel.markedCoefficients e N hN d : ℂ) * (SieveModel.markedCoefficients e N hN f : ℂ) *
      divisorRootPrimePrefix A preCutoff (e (.inl 0)) (e (.inl 1)) L q (extendDivisor e d) (extendDivisor e f) t

def canonicalRetainedPrefixError (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q L R : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    (actualCanonicalPsiWindow A e N hN q aux L R : ℂ)

def canonicalRetainedMain (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    (actualCanonicalRootDensity A e N hN q aux : ℂ)

theorem retainedDivisorPrimePrefix_eq_canonical_center (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (L q t : ℕ) :
    retainedDivisorPrimePrefix A e N hN L q t =
      canonicalRetainedPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t +
      (((t : ℝ) - A.primeForm (e (.inl 0)) L : ℝ) : ℂ) * canonicalRetainedMain A e N hN q := by
  rw [retainedDivisorPrimePrefix, retainedDivisorPrefix_eq_label_windows]
  change ((∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    actualRetainedLabelWindow A e N hN q aux (A.primeForm (e (.inl 0)) L) t : ℝ) : ℂ) = _
  simp only [actualRetainedLabelWindow_centered A e hN, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_mul, sum_add_distrib, ← mul_sum, canonicalRetainedPrefixError, canonicalRetainedMain]

def canonicalRetainedUnitPrefixError (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q L R : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    (actualCanonicalUnitRootWindow A e N hN q aux L R : ℂ)

def canonicalRetainedPrincipalPrefixError (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (q L R : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
    (actualCanonicalPrincipalRootWindow A e N hN q aux L R : ℂ)

theorem canonicalRetainedPrefixError_unit_center (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q L R : ℕ) :
    canonicalRetainedPrefixError A e N hN q L R =
      canonicalRetainedUnitPrefixError A e N hN q L R + canonicalRetainedPrincipalPrefixError A e N hN q L R := by
  simp only [canonicalRetainedPrefixError, canonicalRetainedUnitPrefixError,
    canonicalRetainedPrincipalPrefixError, actualCanonicalPsiWindow_unit_center A e hN,
    Complex.ofReal_add, sum_add_distrib]

end
end Erdos287.ClassicalDI.Dispersion
