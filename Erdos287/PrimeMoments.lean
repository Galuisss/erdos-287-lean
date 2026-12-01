import Erdos287.Grouped

/-! Exact zero-, one-, and two-prime sums underlying the group moments. -/

namespace Erdos287

private theorem sum_sq_of_idempotents {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ^ 2 = f i) :
    (∑ i ∈ s, f i) ^ 2 =
      ∑ i ∈ s, f i + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j := by
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.sum_erase_add s (fun j => f i * f j) hi
  rw [← pow_two, hf i hi] at h
  linarith

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

/-- Prime indicator for one affine form. -/
def primeIndicator (i : Fin k) (n : ℕ) : ℝ := if (A.primeForm i n).Prime then 1 else 0

def groupFiber (group : Fin k → Fin 26) (g : Fin 26) : Finset (Fin k) :=
  Finset.univ.filter (fun i => group i = g)

theorem primeIndicator_nonneg (i : Fin k) (n : ℕ) : 0 ≤ A.primeIndicator i n := by
  unfold primeIndicator
  split_ifs <;> norm_num

theorem primeIndicator_sq (i : Fin k) (n : ℕ) :
    A.primeIndicator i n ^ 2 = A.primeIndicator i n := by
  unfold primeIndicator
  split_ifs <;> norm_num

theorem primeGroupCount_eq_sum (group : Fin k → Fin 26) (n : ℕ) (g : Fin 26) :
    A.primeGroupCount group n g = ∑ i ∈ groupFiber group g, A.primeIndicator i n := by
  classical
  exact Finset.natCast_card_filter _ _

/-- The weighted prime sum for one coordinate. -/
def singlePrimeMoment (t : Finset ℕ) (w : ℕ → ℝ) (i : Fin k) : ℝ :=
  ∑ n ∈ t, w n * A.primeIndicator i n

/-- The weighted simultaneous-prime sum for two coordinates. -/
def pairPrimeMoment (t : Finset ℕ) (w : ℕ → ℝ) (i j : Fin k) : ℝ :=
  ∑ n ∈ t, w n * (A.primeIndicator i n * A.primeIndicator j n)

theorem groupFirstMoment_eq_singlePrimeMoments
    (group : Fin k → Fin 26) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupFirstMoment t w (A.primeGroupCount group) =
      ∑ g : Fin 26, ∑ i ∈ groupFiber group g, A.singlePrimeMoment t w i := by
  classical
  simp only [groupFirstMoment, A.primeGroupCount_eq_sum, Finset.mul_sum,
    singlePrimeMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]

theorem groupSecondMoment_eq_first_add_pairs
    (group : Fin k → Fin 26) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupSecondMoment t w (A.primeGroupCount group) =
      groupFirstMoment t w (A.primeGroupCount group) +
        ∑ g : Fin 26, ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
          A.pairPrimeMoment t w i j := by
  classical
  have hpoint (n : ℕ) (g : Fin 26) : A.primeGroupCount group n g ^ 2 =
      A.primeGroupCount group n g +
        ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
          A.primeIndicator i n * A.primeIndicator j n := by
    rw [A.primeGroupCount_eq_sum]
    exact sum_sq_of_idempotents _ _ (fun i _ => A.primeIndicator_sq i n)
  simp only [groupSecondMoment, hpoint, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum, groupFirstMoment]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rfl

/-- Uniform bounds for the genuine pair-prime sums bound the group second moment. -/
theorem groupSecondMoment_le_of_pair_bounds
    (group : Fin k → Fin 26) (t : Finset ℕ) (w : ℕ → ℝ) (L : ℕ) (U : ℝ)
    (hcard : ∀ g, (groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ groupFiber group g, ∀ j ∈ groupFiber group g,
      i ≠ j → A.pairPrimeMoment t w i j ≤ U) :
    groupSecondMoment t w (A.primeGroupCount group) ≤
      groupFirstMoment t w (A.primeGroupCount group) +
        26 * (L : ℝ) * (L - 1 : ℕ) * U := by
  classical
  rw [A.groupSecondMoment_eq_first_add_pairs]
  apply add_le_add le_rfl
  calc
    (∑ g : Fin 26, ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
        A.pairPrimeMoment t w i j) ≤
        ∑ g : Fin 26, ∑ i ∈ groupFiber group g, ∑ _j ∈ (groupFiber group g).erase i, U := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpair g i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    _ = ∑ _g : Fin 26, (L : ℝ) * (L - 1 : ℕ) * U := by
      apply Finset.sum_congr rfl
      intro g _
      calc
        _ = ∑ _i ∈ groupFiber group g, ((L - 1 : ℕ) : ℝ) * U := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hcard]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end IntegerTemplate

end Erdos287
