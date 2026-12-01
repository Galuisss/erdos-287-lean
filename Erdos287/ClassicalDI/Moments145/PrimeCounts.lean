import Erdos287.ClassicalDI.Template145.Construction
import Erdos287.PrimeMoments

/-! Exact zero-, one-, and two-prime sums underlying the group moments. -/

namespace Erdos287.ClassicalDI.Moments145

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


variable {k : ℕ} (A : IntegerTemplate k)

def groupFiber (group : Fin k → Fin 145) (g : Fin 145) : Finset (Fin k) :=
  Finset.univ.filter (fun i => group i = g)

/-- Number of actual prime affine forms in one of the 145 groups. -/
def primeGroupCount (group : Fin k → Fin 145) (n : ℕ) (g : Fin 145) : ℝ := by
  classical
  exact (((groupFiber group g).filter (fun i => (A.primeForm i n).Prime)).card : ℝ)

theorem primeGroupCount_nonneg (group : Fin k → Fin 145) (n : ℕ) (g : Fin 145) :
    0 ≤ primeGroupCount A group n g := by
  classical
  unfold primeGroupCount
  positivity

theorem primeGroupCount_pos_iff (group : Fin k → Fin 145) (n : ℕ) (g : Fin 145) :
    0 < primeGroupCount A group n g ↔
      ∃ i : Fin k, group i = g ∧ (A.primeForm i n).Prime := by
  classical
  simp [primeGroupCount, groupFiber, Finset.card_pos, Finset.nonempty_def]

theorem primeGroupCount_eq_sum (group : Fin k → Fin 145) (n : ℕ) (g : Fin 145) :
    primeGroupCount A group n g = ∑ i ∈ groupFiber group g, A.primeIndicator i n := by
  classical
  exact Finset.natCast_card_filter _ _

theorem groupFirstMoment_eq_singlePrimeMoments
    (group : Fin k → Fin 145) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupFirstMoment t w (primeGroupCount A group) =
      ∑ g : Fin 145, ∑ i ∈ groupFiber group g, A.singlePrimeMoment t w i := by
  classical
  simp only [groupFirstMoment, primeGroupCount_eq_sum A, Finset.mul_sum,
    IntegerTemplate.singlePrimeMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]

theorem groupSecondMoment_eq_first_add_pairs
    (group : Fin k → Fin 145) (t : Finset ℕ) (w : ℕ → ℝ) :
    groupSecondMoment t w (primeGroupCount A group) =
      groupFirstMoment t w (primeGroupCount A group) +
        ∑ g : Fin 145, ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
          A.pairPrimeMoment t w i j := by
  classical
  have hpoint (n : ℕ) (g : Fin 145) : primeGroupCount A group n g ^ 2 =
      primeGroupCount A group n g +
        ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
          A.primeIndicator i n * A.primeIndicator j n := by
    rw [primeGroupCount_eq_sum A]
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
    (group : Fin k → Fin 145) (t : Finset ℕ) (w : ℕ → ℝ) (L : ℕ) (U : ℝ)
    (hcard : ∀ g, (groupFiber group g).card = L)
    (hpair : ∀ g, ∀ i ∈ groupFiber group g, ∀ j ∈ groupFiber group g,
      i ≠ j → A.pairPrimeMoment t w i j ≤ U) :
    groupSecondMoment t w (primeGroupCount A group) ≤
      groupFirstMoment t w (primeGroupCount A group) +
        145 * (L : ℝ) * (L - 1 : ℕ) * U := by
  classical
  rw [groupSecondMoment_eq_first_add_pairs A]
  apply add_le_add le_rfl
  calc
    (∑ g : Fin 145, ∑ i ∈ groupFiber group g, ∑ j ∈ (groupFiber group g).erase i,
        A.pairPrimeMoment t w i j) ≤
        ∑ g : Fin 145, ∑ i ∈ groupFiber group g, ∑ _j ∈ (groupFiber group g).erase i, U := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpair g i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    _ = ∑ _g : Fin 145, (L : ℝ) * (L - 1 : ℕ) * U := by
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


end Erdos287.ClassicalDI.Moments145

namespace Erdos287.ClassicalDI.Moments145

theorem groupFiber_consecutiveGroups_card (L : ℕ) (g : Fin 145) :
    (groupFiber (Template145.consecutiveGroups L) g).card = L := by
  classical
  have hproj (j : Fin L) : Template145.consecutiveGroups L (finProdFinEquiv (g, j)) = g := by
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (g, j))
  have hcard : (Finset.univ : Finset (Fin L)).card =
      (groupFiber (Template145.consecutiveGroups L) g).card := by
    apply Finset.card_bij (fun j _ => finProdFinEquiv (g, j))
    · intro j _
      simp only [groupFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hproj j
    · intro i _ j _ hij
      exact (Prod.mk.inj (finProdFinEquiv.injective hij)).2
    · intro i hi
      have hg : Template145.consecutiveGroups L i = g := (Finset.mem_filter.mp hi).2
      refine ⟨i.modNat, Finset.mem_univ _, ?_⟩
      have h := finProdFinEquiv.apply_symm_apply i
      rw [← hg]
      exact h
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard.symm

end Erdos287.ClassicalDI.Moments145
