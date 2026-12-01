import Erdos287.SinglePrimeMoment.SmallCoordinate

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin MaynardSieve

/-- Reinsert the first prime divisor `1`, the small-prime divisor, and all retained divisors. -/
def extendSmallDivisor {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (x : (Fin n → ℕ) × ℕ) : Fin k → ℕ :=
  fun i ↦ Sum.elim (fun j : Fin 2 ↦ if j = 0 then 1 else x.2) x.1 (e.symm i)

@[simp] theorem extendSmallDivisor_first {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (x : (Fin n → ℕ) × ℕ) : extendSmallDivisor e x (e (.inl 0)) = 1 := by simp [extendSmallDivisor]

@[simp] theorem extendSmallDivisor_second {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (x : (Fin n → ℕ) × ℕ) : extendSmallDivisor e x (e (.inl 1)) = x.2 := by simp [extendSmallDivisor]

@[simp] theorem extendSmallDivisor_retained {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (x : (Fin n → ℕ) × ℕ) (j : Fin n) : extendSmallDivisor e x (e (.inr j)) = x.1 j := by simp [extendSmallDivisor]

theorem extendSmallDivisor_injective {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) : Function.Injective (extendSmallDivisor e) := by
  intro x y h
  apply Prod.ext
  · funext j
    simpa only [extendSmallDivisor_retained] using congrFun h (e (.inr j))
  · simpa only [extendSmallDivisor_second] using congrFun h (e (.inl 1))

theorem extendSmallDivisor_prod {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (x : (Fin n → ℕ) × ℕ) :
    (∏ j, extendSmallDivisor e x j) = x.2 * ∏ j, x.1 j := by
  rw [← e.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [extendSmallDivisor_first, extendSmallDivisor_second, extendSmallDivisor_retained, one_mul]

def jointSmallCoefficients {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) : (Fin k → ℕ) →₀ ℝ :=
  Finsupp.mapDomain (extendSmallDivisor e) (markedSmallCoefficients e W y h δ a N hh ha hN)

@[simp] theorem jointSmallCoefficients_apply_extend {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (x : (Fin n → ℕ) × ℕ) :
    jointSmallCoefficients e W y h δ a N hh ha hN (extendSmallDivisor e x) =
      markedCoefficients e (coefficients k h δ N hh hN) x.1 * smallPrimeCoefficient W y a N x.2 := by
  rw [jointSmallCoefficients, Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e), markedSmallCoefficients_apply]

theorem jointSmallCoefficients_support {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    (jointSmallCoefficients e W y h δ a N hh ha hN).support =
      (markedSmallCoefficients e W y h δ a N hh ha hN).support.image (extendSmallDivisor e) :=
  Finsupp.mapDomain_support_of_injective (extendSmallDivisor_injective e) _

attribute [local irreducible] sieveDimension

theorem sieve_jointSmallCoefficients_support {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (W y : ℕ) {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (jointSmallCoefficients e W y sieveKernelH sieveDelta (sieveDelta ^ 2) N sieveKernelH_pos
      (by norm_num [sieveDelta]) hN).support) :
    (∀ j, 0 < d j) ∧ ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (sieveDelta + 2 * sieveDelta ^ 2) ∧
      d (e (.inl 0)) = 1 ∧ (d (e (.inl 1))).Coprime W ∧
        ∀ p ∈ (d (e (.inl 1))).primeFactors, p ≤ y := by
  rw [jointSmallCoefficients_support] at hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  have hprod := Finsupp.mem_support_iff.mp hx
  rw [markedSmallCoefficients_apply] at hprod
  have hord := (mul_ne_zero_iff.mp hprod).1
  have hrho := (mul_ne_zero_iff.mp hprod).2
  have hl : x.1 ∈ (sieveMarkedCoefficients e N hN).support := Finsupp.mem_support_iff.mpr hord
  obtain ⟨hpos, hNprod⟩ := sieveMarkedCoefficients_support e hN hl
  obtain ⟨hrpos, hrN, hrW, hry⟩ := smallPrimeCoefficient_ne_zero_support W y (by norm_num [sieveDelta]) hN hrho
  refine ⟨?_, ?_, extendSmallDivisor_first e x, ?_, ?_⟩
  · intro j
    obtain ⟨u, rfl⟩ := e.surjective j
    rcases u with b | r
    · fin_cases b
      · simp [extendSmallDivisor]
      · simpa [extendSmallDivisor] using hrpos
    · simpa only [extendSmallDivisor_retained] using hpos r
  · rw [extendSmallDivisor_prod, Nat.cast_mul]
    calc
      _ ≤ N ^ (2 * sieveDelta ^ 2) * N ^ sieveDelta := mul_le_mul hrN hNprod (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < N)]; congr 1; ring
  · simpa only [extendSmallDivisor_second] using hrW
  · simpa only [extendSmallDivisor_second] using hry

theorem abs_sieve_jointSmallCoefficients_le_one {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (W y : ℕ) (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    |jointSmallCoefficients e W y sieveKernelH sieveDelta (sieveDelta ^ 2) N sieveKernelH_pos
      (by norm_num [sieveDelta]) hN d| ≤ 1 := by
  classical
  by_cases hd : d ∈ (jointSmallCoefficients e W y sieveKernelH sieveDelta (sieveDelta ^ 2) N sieveKernelH_pos
      (by norm_num [sieveDelta]) hN).support
  · rw [jointSmallCoefficients_support] at hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    rw [jointSmallCoefficients, Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e)]
    exact abs_sieve_markedSmallCoefficients_le_one e W y N hN x
  · have hz := Finsupp.notMem_support_iff.mp hd
    rw [hz, abs_zero]
    norm_num

end

end Erdos287.SinglePrimeMoment
