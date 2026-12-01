import Erdos287.SinglePrimeMoment.SmallJoint

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin MaynardSieve

/-- The BFM divisor sum with both prime coordinates fixed to unit divisors. -/
def retainedDivisorSum {k n : ℕ} (A : IntegerTemplate k) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ lam.support with (∀ j, d j ∣ A.primeForm (e (.inr j)) r), lam d

theorem extendSmallDivisor_dvd_iff {k n : ℕ} (A : IntegerTemplate k) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (x : (Fin n → ℕ) × ℕ) (r : ℕ) :
    (∀ i, extendSmallDivisor e x i ∣ A.primeForm i r) ↔
      x.2 ∣ A.primeForm (e (.inl 1)) r ∧ ∀ j, x.1 j ∣ A.primeForm (e (.inr j)) r := by
  constructor
  · intro h
    exact ⟨by simpa only [extendSmallDivisor_second] using h (e (.inl 1)),
      fun j ↦ by simpa only [extendSmallDivisor_retained] using h (e (.inr j))⟩
  · rintro ⟨hs, ho⟩ i
    obtain ⟨u, rfl⟩ := e.surjective i
    rcases u with b | j
    · fin_cases b
      · simp [extendSmallDivisor]
      · simpa [extendSmallDivisor] using hs
    · simpa only [extendSmallDivisor_retained] using ho j

theorem smallPrime_divisorSum_eq_supported (W y : ℕ) (a N : ℝ) (ha : 0 < a) (hN : 1 < N)
    {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors, smallPrimeCoefficient W y a N d) =
      ∑ d ∈ (smallPrimeCoefficients W y a N ha hN).support with d ∣ r, smallPrimeCoefficients W y a N ha hN d := by
  classical
  let rho := smallPrimeCoefficients W y a N ha hN
  have hleft : (∑ d ∈ r.divisors, rho d) = ∑ d ∈ r.divisors with d ∈ rho.support, rho d :=
    (Finset.sum_filter_of_ne (fun d _ hne ↦ Finsupp.mem_support_iff.mpr hne)).symm
  change (∑ d ∈ r.divisors, rho d) = _
  rw [hleft]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hs⟩
    exact ⟨hs, hd⟩
  · rintro ⟨hs, hd⟩
    exact ⟨⟨hd, hr⟩, hs⟩

theorem markedSmallCoefficients_support_product {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    (markedSmallCoefficients e W y h δ a N hh ha hN).support =
      (markedCoefficients e (coefficients k h δ N hh hN)).support ×ˢ (smallPrimeCoefficients W y a N ha hN).support := by
  classical
  ext x
  simp only [Finsupp.mem_support_iff, markedSmallCoefficients_apply, Finset.mem_product,
    smallPrimeCoefficients_apply, mul_ne_zero_iff]

theorem jointSmall_divisorSum_factorization {k n : ℕ} (A : IntegerTemplate k) (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (r : ℕ) :
    divisorSum A.primeSlopes (jointSmallCoefficients e W y h δ a N hh ha hN) r =
      retainedDivisorSum A e (markedCoefficients e (coefficients k h δ N hh hN)) r *
        ∑ d ∈ (A.primeForm (e (.inl 1)) r).divisors, smallPrimeCoefficient W y a N d := by
  classical
  let lam := markedCoefficients e (coefficients k h δ N hh hN)
  let rho := smallPrimeCoefficients W y a N ha hN
  have hmap : divisorSum A.primeSlopes (jointSmallCoefficients e W y h δ a N hh ha hN) r =
      ∑ x ∈ (markedSmallCoefficients e W y h δ a N hh ha hN).support,
        if ∀ i, extendSmallDivisor e x i ∣ A.primeForm i r then lam x.1 * rho x.2 else 0 := by
    rw [divisorSum, jointSmallCoefficients_support, Finset.sum_filter]
    rw [Finset.sum_image (extendSmallDivisor_injective e).injOn]
    apply Finset.sum_congr rfl
    intro x _
    rw [jointSmallCoefficients_apply_extend]
    simp only [IntegerTemplate.affineForm_primeSlopes]
    rfl
  rw [hmap, markedSmallCoefficients_support_product, Finset.sum_product]
  rw [smallPrime_divisorSum_eq_supported W y a N ha hN (by exact ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne')]
  unfold retainedDivisorSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro f _
  simp only [extendSmallDivisor_dvd_iff]
  by_cases hd : ∀ j, d j ∣ A.primeForm (e (.inr j)) r <;>
    by_cases hf : f ∣ A.primeForm (e (.inl 1)) r <;> simp [hd, hf, lam, rho]

theorem jointSmall_maynardWeight_factorization {k n : ℕ} (A : IntegerTemplate k) (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (r : ℕ) :
    A.maynardWeight (jointSmallCoefficients e W y h δ a N hh ha hN) r =
      (retainedDivisorSum A e (markedCoefficients e (coefficients k h δ N hh hN)) r) ^ 2 *
        smallPrimeSquareWeight W y a N (A.primeForm (e (.inl 1)) r) := by
  unfold IntegerTemplate.maynardWeight MaynardSieve.squareWeight
  rw [jointSmall_divisorSum_factorization]
  exact mul_pow _ _ 2

end

end Erdos287.SinglePrimeMoment
