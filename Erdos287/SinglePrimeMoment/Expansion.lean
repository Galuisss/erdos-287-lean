import Erdos287.SinglePrimeMoment.Support

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve


def markedSupport {k : ℕ} (lam : (Fin k → ℕ) →₀ ℝ) (i : Fin k) : Finset (Fin k → ℕ) :=
  lam.support.filter fun d ↦ d i = 1

theorem marked_pairSum_eq_zero {k : ℕ} (A : IntegerTemplate k) {h δ N : ℝ}
    (hh : 0 < h) (hN : 1 < N) (hδ : δ ≤ 1) (T : Finset ℕ) (P : ℕ → Prop) (i : Fin k)
    (hT : ∀ n ∈ T, N ≤ n) {d e : Fin k → ℕ}
    (hd : d ∈ (coefficients k h δ N hh hN).support) (he : e ∈ (coefficients k h δ N hh hN).support)
    (hbad : ¬(d i = 1 ∧ e i = 1)) : pairSum A.primeSlopes T P (A.primeIndicator i) d e = 0 := by
  classical
  unfold pairSum
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs with hdiv
  · unfold IntegerTemplate.primeIndicator
    split_ifs with hp
    · exact (hbad (marked_pair_eq_one hh hN hd he i hp
        (primeForm_gt_support_scale A i hN hδ (hT n hn)) (hdiv.2 i))).elim
    · rfl
  · rfl

theorem singlePrimeMoment_filtered_expansion {k : ℕ} (A : IntegerTemplate k)
    (lam : (Fin k → ℕ) →₀ ℝ) (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (i : Fin k) :
    A.singlePrimeMoment T (fun n ↦ if P n then A.maynardWeight lam n else 0) i =
      ∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e * pairSum A.primeSlopes T P (A.primeIndicator i) d e := by
  classical
  rw [← sum_squareWeight A.primeSlopes lam T P (A.primeIndicator i)]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : P n <;> simp [IntegerTemplate.maynardWeight, hn, mul_comm]

theorem singlePrimeMoment_marked_expansion {k : ℕ} (A : IntegerTemplate k) {h δ N : ℝ}
    (hh : 0 < h) (hN : 1 < N) (hδ : δ ≤ 1) (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (i : Fin k)
    (hT : ∀ n ∈ T, N ≤ n) :
    let lam := coefficients k h δ N hh hN
    A.singlePrimeMoment T (fun n ↦ if P n then A.maynardWeight lam n else 0) i =
      ∑ d ∈ markedSupport lam i, ∑ e ∈ markedSupport lam i,
        lam d * lam e * pairSum A.primeSlopes T P (A.primeIndicator i) d e := by
  classical
  dsimp only
  rw [singlePrimeMoment_filtered_expansion]
  simp only [markedSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdi : d i = 1
  · simp only [hdi, ite_true]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hei : e i = 1
    · simp only [hei, ite_true]
    · simp only [hei, ite_false]
      rw [marked_pairSum_eq_zero A hh hN hδ T P i hT hd he (fun h ↦ hei h.2), mul_zero]
  · simp only [hdi, ite_false]
    apply Finset.sum_eq_zero
    intro e he
    rw [marked_pairSum_eq_zero A hh hN hδ T P i hT hd he (fun h ↦ hdi h.1), mul_zero]

attribute [local irreducible] sieveDimension

theorem sieve_singlePrimeMoment_marked_expansion (A : IntegerTemplate sieveDimension)
    {N : ℝ} (hN : 1 < N) (U L R : ℕ) (hNL : N ≤ L) (i : Fin sieveDimension) :
    let lam := sieveCoefficients N hN
    A.singlePrimeMoment (Finset.Ioc L R)
      (fun n ↦ if n ≡ 0 [MOD preSieveModulus U A.modulus] then A.maynardWeight lam n else 0) i =
      ∑ d ∈ markedSupport lam i, ∑ e ∈ markedSupport lam i,
        lam d * lam e * pairSum A.primeSlopes (Finset.Ioc L R)
          (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (A.primeIndicator i) d e := by
  simpa only [sieveCoefficients] using singlePrimeMoment_marked_expansion (h := sieveKernelH) (δ := sieveDelta) A sieveKernelH_pos hN
    (by norm_num [sieveDelta]) (Finset.Ioc L R) (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) i
    (fun n hn ↦ hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le))

end

end Erdos287.SinglePrimeMoment
