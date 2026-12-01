import Erdos287.ClassicalDI.Moments145.KernelLowerBounds
import Erdos287.ClassicalDI.Moments145.PrimeCounts
import Erdos287.ClassicalDI.Moments145.Ratio

/-! The actual aggregate first group moment, with the numerical kernel lower bound. -/

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

open KernelIntegrals

theorem one_lt_of_thousand_le {N : ℝ} (hN : 1000 ≤ N) : 1 < N := by linarith

def zeroReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  ((Template145.sieveWindowUpper N : ℝ) - Template145.sieveWindowLower N) * smoothI /
    ZeroMomentMellin.zeroMomentNormalizationR sieveDimension SieveModel.preCutoff A.modulus N

def primeReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  ((Template145.sieveWindowUpper N : ℝ) - Template145.sieveWindowLower N) * smoothJ /
    ZeroMomentMellin.zeroMomentNormalizationR sieveDimension SieveModel.preCutoff A.modulus N

theorem zeroReference_pos (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : 1000 ≤ N) : 0 < zeroReference A N := by
  apply div_pos (mul_pos (by linarith [(Template145.sieveWindow_bounds hN).2.2]) smoothI_pos)
  exact ZeroMomentMellin.zeroMomentNormalizationR_pos _ _ _ (one_lt_of_thousand_le hN)


attribute [local irreducible] sieveDimension M0

theorem groupFirstMoment_eq_sum_coordinates {k : ℕ} (A : IntegerTemplate k)
    (group : Fin k → Fin 145) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupFirstMoment t w (primeGroupCount A group) = ∑ i, A.singlePrimeMoment t w i := by
  rw [groupFirstMoment_eq_singlePrimeMoments A]
  simp only [groupFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  letI : DecidableEq (Fin 145) := instDecidableEqFin 145
  exact Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin 145)) (group i)
    (fun _ : Fin 145 => A.singlePrimeMoment t w i) (Finset.mem_univ (group i))

theorem actualSieve_first_reference (A : IntegerTemplate sieveDimension) (N : ℝ) :
    (sieveDimension : ℝ) * primeReference A N =
      ((sieveDimension : ℝ) * smoothJ / smoothI) * zeroReference A N := by
  unfold primeReference zeroReference
  field_simp [smoothI_pos.ne']

theorem actualSieve_groupFirst_lower (A : IntegerTemplate sieveDimension)
    {N : ℝ}
    (hN : 1000 ≤ N) (group : Fin sieveDimension → Fin 145)
    (hsingle : ∀ i, (1 - momentError) * primeReference A N ≤
      A.singlePrimeMoment (SieveModel.sieveSet A N)
        (SieveModel.weight A N (one_lt_of_thousand_le hN)) i) :
    (1 - momentRelativeError) * (1 - kernelRelativeError) * kernelT *
        zeroReference A N ≤
      groupFirstMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_thousand_le hN))
        (primeGroupCount A group) := by
  have hfirst : (sieveDimension : ℝ) * ((1 - momentRelativeError) * primeReference A N) ≤
      ∑ i : Fin sieveDimension, A.singlePrimeMoment (SieveModel.sieveSet A N)
        (SieveModel.weight A N (one_lt_of_thousand_le hN)) i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hsingle i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      momentRelativeError] using hs
  have hkernel := mul_le_mul_of_nonneg_right sieveSmooth_J_ratio
    (zeroReference_pos A hN).le
  rw [← actualSieve_first_reference] at hkernel
  have hm := mul_le_mul_of_nonneg_left hkernel
    (by norm_num [momentRelativeError, momentError] : 0 ≤ 1 - momentRelativeError)
  rw [groupFirstMoment_eq_sum_coordinates]
  calc
    _ ≤ (sieveDimension : ℝ) * ((1 - momentRelativeError) * primeReference A N) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hm
    _ ≤ _ := hfirst

theorem actualSieve_groupFirst_pos (A : IntegerTemplate sieveDimension)
    {N : ℝ}
    (hN : 1000 ≤ N) (group : Fin sieveDimension → Fin 145)
    (hsingle : ∀ i, (1 - momentError) * primeReference A N ≤
      A.singlePrimeMoment (SieveModel.sieveSet A N)
        (SieveModel.weight A N (one_lt_of_thousand_le hN)) i) :
    0 < groupFirstMoment (SieveModel.sieveSet A N)
      (SieveModel.weight A N (one_lt_of_thousand_le hN)) (primeGroupCount A group) := by
  have ht : 0 < kernelT := lt_trans (by norm_num) kernelT_gt
  have hlow : 0 < (1 - momentRelativeError) * (1 - kernelRelativeError) * kernelT *
      zeroReference A N := by
    exact mul_pos (mul_pos (mul_pos (by norm_num [momentRelativeError, momentError])
      (by norm_num [kernelRelativeError, momentEta])) ht) (zeroReference_pos A hN)
  exact hlow.trans_le (actualSieve_groupFirst_lower A hN group hsingle)

end

end Erdos287.ClassicalDI.Moments145
