import Erdos287.SieveWeights.PrimeGapsTheory.Discrete.FinMulAntidiag
import Mathlib

/-! Counting divisor tuples by their product, uniformly in the sieve dimension. -/

namespace Erdos287

theorem divisor_tuple_card_bound (k R : ℕ) :
    ((Nat.finMulAntidiagLE (Fin (k + 1)) R).card : ℝ) ≤
      (R : ℝ) * (∑ j ∈ Finset.Icc 1 R, 1 / (j : ℝ)) ^ k := by
  classical
  let S : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.Icc 1 R)
  let T : Finset ((d : Fin k → ℕ) × ℕ) :=
    S.sigma (fun d => Finset.Icc 1 (R / ∏ i, d i))
  have hP (d : Fin k → ℕ) (hd : d ∈ S) : 0 < ∏ i, d i := by
    apply Finset.prod_pos
    intro i _
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)).1
  have hcard : (Nat.finMulAntidiagLE (Fin (k + 1)) R).card = T.card := by
    apply Finset.card_bij (fun d _ => ⟨Fin.tail d, d 0⟩)
    · intro d hd
      obtain ⟨hprod, hnonzero⟩ := Nat.mem_finMulAntidiagLE_iff.mp hd
      have hall := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1)
      have htail : Fin.tail d ∈ S := by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact hall i.succ
      have hp := hP (Fin.tail d) htail
      apply Finset.mem_sigma.mpr
      refine ⟨htail, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hnonzero 0), ?_⟩⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      simpa only [Fin.prod_univ_succ, Fin.tail] using hprod
    · intro d _ e _ heq
      have ht : Fin.tail d = Fin.tail e := congrArg Sigma.fst heq
      have hh : d 0 = e 0 := congrArg Sigma.snd heq
      rw [← Fin.cons_self_tail d, ← Fin.cons_self_tail e, hh, ht]
    · intro p hp
      obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hp
      obtain ⟨ha0, habound⟩ := Finset.mem_Icc.mp ha
      have hdp := hP p.1 hd
      refine ⟨Fin.cons p.2 p.1, ?_, ?_⟩
      · apply Nat.mem_finMulAntidiagLE_iff.mpr
        constructor
        · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact (Nat.le_div_iff_mul_le hdp).mp habound
        · intro i
          refine Fin.cases (Nat.ne_of_gt ha0) (fun j => ?_) i
          exact Nat.ne_of_gt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd j)).1
      · simp only [Fin.tail_cons, Fin.cons_zero]
  rw [hcard]
  have hcount : (T.card : ℝ) = ∑ d ∈ S, ((R / ∏ i, d i : ℕ) : ℝ) := by
    dsimp [T]
    simp [Nat.card_Icc, Nat.cast_sum]
  rw [hcount]
  calc
    (∑ d ∈ S, ((R / ∏ i, d i : ℕ) : ℝ)) ≤
        ∑ d ∈ S, (R : ℝ) / (∏ i, d i : ℕ) :=
      Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = (R : ℝ) * ∑ d ∈ S, ∏ i, (1 / (d i : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp [Nat.cast_prod, Finset.prod_inv_distrib, div_eq_mul_inv]
    _ = _ := by
      have hsum := Finset.sum_prod_piFinset (ι := Fin k) (Finset.Icc 1 R)
        (fun _ (j : ℕ) => 1 / (j : ℝ))
      simpa only [S, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        congrArg (fun z : ℝ => (R : ℝ) * z) hsum

theorem divisor_tuple_card_bound_log (k R : ℕ) :
    ((Nat.finMulAntidiagLE (Fin (k + 1)) R).card : ℝ) ≤
      (R : ℝ) * (1 + Real.log R) ^ k := by
  have hsum : (∑ j ∈ Finset.Icc 1 R, 1 / (j : ℝ)) ≤ 1 + Real.log R := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log R
  have hpos : 0 ≤ ∑ j ∈ Finset.Icc 1 R, 1 / (j : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  exact (divisor_tuple_card_bound k R).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hsum k) (Nat.cast_nonneg R))

/-- Product support gives a dimension-uniform coefficient mass bound. -/
theorem finsupp_tuple_l1_bound (k R : ℕ) (lam : (Fin (k + 1) → ℕ) →₀ ℝ)
    (hsupport : lam.support ⊆ Nat.finMulAntidiagLE (Fin (k + 1)) R)
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) :
    (∑ d ∈ lam.support, |lam d|) ≤ (R : ℝ) * (1 + Real.log R) ^ k := by
  calc
    (∑ d ∈ lam.support, |lam d|) ≤ ∑ _d ∈ lam.support, (1 : ℝ) :=
      Finset.sum_le_sum hcoeff
    _ = (lam.support.card : ℝ) := by simp
    _ ≤ ((Nat.finMulAntidiagLE (Fin (k + 1)) R).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsupport
    _ ≤ _ := divisor_tuple_card_bound_log k R

theorem finsupp_tuple_l1_bound_pos {k : ℕ} (hk : 0 < k) (R : ℕ)
    (lam : (Fin k → ℕ) →₀ ℝ)
    (hsupport : lam.support ⊆ Nat.finMulAntidiagLE (Fin k) R)
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1) :
    (∑ d ∈ lam.support, |lam d|) ≤ (R : ℝ) * (1 + Real.log R) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    finsupp_tuple_l1_bound j R lam hsupport hcoeff

/-- The full signed double expansion keeps its error within the coefficient mass squared. -/
theorem weighted_double_error_le {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (r : ι → ι → ℝ) {E : ℝ}
    (hr : ∀ d ∈ s, ∀ e ∈ s, |r d e| ≤ E) :
    |∑ d ∈ s, ∑ e ∈ s, lam d * lam e * r d e| ≤ E * (∑ d ∈ s, |lam d|) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ s, |∑ e ∈ s, lam d * lam e * r d e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ s, ∑ e ∈ s, |lam d * lam e * r d e| := by
      exact Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ s, ∑ e ∈ s, E * (|lam d| * |lam e|) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hr d hd e he)
        (mul_nonneg (abs_nonneg (lam d)) (abs_nonneg (lam e)))]
    _ = _ := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]

/-- Explicit CRT-rounding budget for the complete finite sieve expansion. -/
theorem finsupp_tuple_double_error_bound {k : ℕ} (hk : 0 < k) (R : ℕ)
    (lam : (Fin k → ℕ) →₀ ℝ) (r : (Fin k → ℕ) → (Fin k → ℕ) → ℝ)
    (hsupport : lam.support ⊆ Nat.finMulAntidiagLE (Fin k) R)
    (hcoeff : ∀ d ∈ lam.support, |lam d| ≤ 1)
    (hr : ∀ d ∈ lam.support, ∀ e ∈ lam.support, |r d e| ≤ 1) :
    |∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e * r d e| ≤
      (R : ℝ) ^ 2 * (1 + Real.log R) ^ (2 * (k - 1)) := by
  have hmass : 0 ≤ ∑ d ∈ lam.support, |lam d| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc
    _ ≤ (∑ d ∈ lam.support, |lam d|) ^ 2 := by
      simpa only [one_mul] using weighted_double_error_le lam.support lam r hr
    _ ≤ ((R : ℝ) * (1 + Real.log R) ^ (k - 1)) ^ 2 :=
      pow_le_pow_left₀ hmass (finsupp_tuple_l1_bound_pos hk R lam hsupport hcoeff) 2
    _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; omega

end Erdos287
