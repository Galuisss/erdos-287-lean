import Erdos287.SinglePrimeMoment.PairEstimate

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve

/-- A prime test with an arbitrary weight on its prime value. -/
def primeTest {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if (A.primeForm i n).Prime then f (A.primeForm i n) else 0

def logPrimeMoment {k : ℕ} (A : IntegerTemplate k) (U L R : ℕ)
    (lam : (Fin k → ℕ) →₀ ℝ) (i : Fin k) : ℝ :=
  ∑ n ∈ Finset.Ioc L R,
    (if n ≡ 0 [MOD preSieveModulus U A.modulus] then A.maynardWeight lam n else 0) *
      primeTest A i (fun p ↦ Real.log p) n

def singlePrimeMain {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (lam : (Fin k → ℕ) →₀ ℝ) (i : Fin k) : ℝ :=
  ∑ d ∈ markedSupport lam i, ∑ e ∈ markedSupport lam i, lam d * lam e * primePairDensity A U d e

theorem primeTest_marked_pairSum_eq_zero {k : ℕ} (A : IntegerTemplate k) {h δ N : ℝ}
    (hh : 0 < h) (hN : 1 < N) (hδ : δ ≤ 1) (T : Finset ℕ) (P : ℕ → Prop) (i : Fin k)
    (f : ℕ → ℝ) (hT : ∀ n ∈ T, N ≤ n) {d e : Fin k → ℕ}
    (hd : d ∈ (coefficients k h δ N hh hN).support)
    (he : e ∈ (coefficients k h δ N hh hN).support) (hbad : ¬(d i = 1 ∧ e i = 1)) :
    pairSum A.primeSlopes T P (primeTest A i f) d e = 0 := by
  classical
  unfold pairSum primeTest
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs with hdiv hp
  · exact (hbad (marked_pair_eq_one hh hN hd he i hp
      (primeForm_gt_support_scale A i hN hδ (hT n hn)) (hdiv.2 i))).elim
  · rfl
  · rfl

theorem primeTest_marked_expansion {k : ℕ} (A : IntegerTemplate k) {h δ N : ℝ}
    (hh : 0 < h) (hN : 1 < N) (hδ : δ ≤ 1) (T : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (i : Fin k) (f : ℕ → ℝ) (hT : ∀ n ∈ T, N ≤ n) :
    let lam := coefficients k h δ N hh hN
    (∑ n ∈ T, (if P n then A.maynardWeight lam n else 0) * primeTest A i f n) =
      ∑ d ∈ markedSupport lam i, ∑ e ∈ markedSupport lam i,
        lam d * lam e * pairSum A.primeSlopes T P (primeTest A i f) d e := by
  classical
  dsimp only
  have hexp := sum_squareWeight A.primeSlopes (coefficients k h δ N hh hN) T P (primeTest A i f)
  have hleft : (∑ n ∈ T, (if P n then A.maynardWeight (coefficients k h δ N hh hN) n else 0) *
      primeTest A i f n) = ∑ n ∈ T, if P n then primeTest A i f n *
        squareWeight A.primeSlopes (coefficients k h δ N hh hN) n else 0 := by
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : P n <;> simp [IntegerTemplate.maynardWeight, hn, mul_comm]
  rw [hleft]
  trans ∑ d ∈ (coefficients k h δ N hh hN).support,
    ∑ e ∈ (coefficients k h δ N hh hN).support,
      (coefficients k h δ N hh hN) d * (coefficients k h δ N hh hN) e *
        pairSum A.primeSlopes T P (primeTest A i f) d e
  · convert hexp using 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1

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
      rw [primeTest_marked_pairSum_eq_zero A hh hN hδ T P i f hT hd he (fun h ↦ hei h.2), mul_zero]
  · simp only [hdi, ite_false]
    apply Finset.sum_eq_zero
    intro e he
    rw [primeTest_marked_pairSum_eq_zero A hh hN hδ T P i f hT hd he (fun h ↦ hdi h.1), mul_zero]

/-- The finite arithmetic estimate retains the exact coefficient mass. -/
theorem logPrimeMoment_error {k : ℕ} (A : IntegerTemplate k) {h δ N : ℝ}
    (hh : 0 < h) (hN : 1 < N) (hδ : δ ≤ 1) (U L R : ℕ) (i : Fin k)
    (hNL : N ≤ L) (hLR : L ≤ R) (hL : Real.exp 128 ≤ (A.primeForm i L : ℝ))
    (hQ : ∀ d ∈ markedSupport (coefficients k h δ N hh hN) i,
      ∀ e ∈ markedSupport (coefficients k h δ N hh hN) i,
        primeModulus A U i d e ≤ A.primeForm i L) :
    let lam := coefficients k h δ N hh hN
    |logPrimeMoment A U L R lam i - ((R : ℝ) - L) * singlePrimeMain A U lam i| ≤
      (primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R)) *
        (∑ d ∈ lam.support, |lam d|) ^ 2 := by
  classical
  dsimp only
  let lam := coefficients k h δ N hh hN
  let E := primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R)
  have hexp := primeTest_marked_expansion A hh hN hδ (Finset.Ioc L R)
    (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) i (fun p ↦ Real.log p)
    (fun n hn ↦ hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le))
  have hid : logPrimeMoment A U L R lam i - ((R : ℝ) - L) * singlePrimeMain A U lam i =
      ∑ d ∈ markedSupport lam i, ∑ e ∈ markedSupport lam i, lam d * lam e *
        (pairSum A.primeSlopes (Finset.Ioc L R)
          (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (primeTest A i (fun p ↦ Real.log p)) d e -
          ((R : ℝ) - L) * primePairDensity A U d e) := by
    rw [show logPrimeMoment A U L R lam i = _ from hexp]
    unfold singlePrimeMain
    simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hpair := weighted_double_error_le (markedSupport lam i) lam
    (fun d e ↦ pairSum A.primeSlopes (Finset.Ioc L R)
      (fun n ↦ n ≡ 0 [MOD preSieveModulus U A.modulus]) (primeTest A i (fun p ↦ Real.log p)) d e -
        ((R : ℝ) - L) * primePairDensity A U d e) (E := E) (by
    intro d hd e he
    obtain ⟨hds, hdi⟩ := Finset.mem_filter.mp hd
    obtain ⟨hes, hei⟩ := Finset.mem_filter.mp he
    exact pairLogPrimeSum_error A U i d e L R hLR (coefficients_support hh hN hds).1
      (coefficients_support hh hN hes).1 hdi hei hL (hQ d hd e he))
  rw [hid]
  have hm : (∑ d ∈ markedSupport lam i, |lam d|) ≤ ∑ d ∈ lam.support, |lam d| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)
  have hE : 0 ≤ E := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ A.primeForm i L by
      exact_mod_cast (show 1 ≤ A.primeForm i L by have := primeForm_gt_variable A i L; omega))
    have hr := Real.log_nonneg (show (1 : ℝ) ≤ A.primeForm i R by
      exact_mod_cast (show 1 ≤ A.primeForm i R by have := primeForm_gt_variable A i R; omega))
    dsimp [E, primeProgressionError]
    positivity
  exact hpair.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hm 2) hE)

end

end Erdos287.SinglePrimeMoment
