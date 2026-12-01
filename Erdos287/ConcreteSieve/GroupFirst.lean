import Erdos287.ConcreteSieve.SinglePrime

/-! The actual aggregate first group moment, with the numerical kernel lower bound. -/

namespace Erdos287

noncomputable section

open KernelIntegrals

attribute [local irreducible] sieveDimension M26

theorem groupFirstMoment_eq_sum_coordinates {k : ℕ} (A : IntegerTemplate k)
    (group : Fin k → Fin 26) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupFirstMoment t w (A.primeGroupCount group) = ∑ i, A.singlePrimeMoment t w i := by
  rw [A.groupFirstMoment_eq_singlePrimeMoments]
  simp only [IntegerTemplate.groupFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  letI : DecidableEq (Fin 26) := instDecidableEqFin 26
  exact Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin 26)) (group i)
    (fun _ : Fin 26 => A.singlePrimeMoment t w i) (Finset.mem_univ (group i))

theorem actualSieve_first_reference (A : IntegerTemplate sieveDimension) (N : ℝ) :
    (sieveDimension : ℝ) * actualSievePrimeReference A N =
      ((sieveDimension : ℝ) * sieveSmoothJ / sieveSmoothI) * actualSieveZeroReference A N := by
  unfold actualSievePrimeReference SinglePrimeMoment.singlePrimeReference
    actualSieveZeroReference ZeroMomentMellin.zeroMomentReference
  field_simp [sieveSmoothI_pos.ne']

theorem actualSieve_groupFirst_lower (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26) :
    (1 - momentRelativeError) * (1 - kernelRelativeError) * sieveKernelT *
        actualSieveZeroReference A N ≤
      groupFirstMoment (actualSieveSet A N) (actualSieveWeight A N (one_lt_of_M26_quarter_le hN))
        (A.primeGroupCount group) := by
  have hfirst : (sieveDimension : ℝ) * ((1 - momentRelativeError) * actualSievePrimeReference A N) ≤
      ∑ i : Fin sieveDimension, A.singlePrimeMoment (actualSieveSet A N)
        (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (actualSieve_singlePrime_bounds A hD hN i).2.1)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      momentRelativeError] using hs
  have hkernel := mul_le_mul_of_nonneg_right sieveSmooth_J_ratio
    (actualSieveZeroReference_pos A hN).le
  rw [← actualSieve_first_reference] at hkernel
  have hm := mul_le_mul_of_nonneg_left hkernel
    (by norm_num [momentRelativeError] : 0 ≤ 1 - momentRelativeError)
  rw [groupFirstMoment_eq_sum_coordinates]
  calc
    _ ≤ (sieveDimension : ℝ) * ((1 - momentRelativeError) * actualSievePrimeReference A N) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
    _ ≤ _ := hfirst

theorem actualSieve_groupFirst_pos (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (group : Fin sieveDimension → Fin 26) :
    0 < groupFirstMoment (actualSieveSet A N)
      (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) (A.primeGroupCount group) := by
  have ht : 0 < sieveKernelT := lt_trans (by norm_num) sieveKernelT_gt
  have hlow : 0 < (1 - momentRelativeError) * (1 - kernelRelativeError) * sieveKernelT *
      actualSieveZeroReference A N := by
    exact mul_pos (mul_pos (mul_pos (by norm_num [momentRelativeError])
      (by norm_num [kernelRelativeError])) ht) (actualSieveZeroReference_pos A hN)
  exact hlow.trans_le (actualSieve_groupFirst_lower A hD hN group)

end

end Erdos287
