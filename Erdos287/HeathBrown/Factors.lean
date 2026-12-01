import Erdos287.HeathBrown.Identity
import Lean.Elab.Tactic.Omega

/-! Finite ordered-factor expansions of the Heath–Brown convolution terms. -/

noncomputable section

open Finset ArithmeticFunction
open scoped BigOperators

namespace Erdos287.HeathBrown

/-- Ordered factorizations into `k` positive factors. -/
def factorizations : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | k + 1, n => n.divisorsAntidiagonal.biUnion fun p =>
      (factorizations k p.2).image (List.cons p.1)

lemma factorizations_length {k n : ℕ} {ds : List ℕ} (h : ds ∈ factorizations k n) :
    ds.length = k := by
  induction k generalizing n ds with
  | zero =>
      by_cases hn : n = 1
      · have hds : ds = [] := by simpa [factorizations, hn] using h
        simp [hds]
      · simp [factorizations, hn] at h
  | succ k ih =>
      simp only [factorizations, Finset.mem_biUnion, Finset.mem_image] at h
      obtain ⟨p, _, ds, hds, rfl⟩ := h
      simp [ih hds]

lemma factorizations_prod {k n : ℕ} {ds : List ℕ} (h : ds ∈ factorizations k n) :
    ds.prod = n := by
  induction k generalizing n ds with
  | zero =>
      by_cases hn : n = 1
      · have hds : ds = [] := by simpa [factorizations, hn] using h
        simp [hds, hn]
      · simp [factorizations, hn] at h
  | succ k ih =>
      simp only [factorizations, Finset.mem_biUnion, Finset.mem_image] at h
      obtain ⟨p, hp, ds, hds, rfl⟩ := h
      simpa only [List.prod_cons, ih hds] using (Nat.mem_divisorsAntidiagonal.mp hp).1

lemma factorizations_pos {k n : ℕ} {ds : List ℕ} (h : ds ∈ factorizations k n) :
    ∀ d ∈ ds, 0 < d := by
  induction k generalizing n ds with
  | zero =>
      have : ds = [] := List.length_eq_zero_iff.mp (factorizations_length h)
      simp [this]
  | succ k ih =>
      simp only [factorizations, Finset.mem_biUnion, Finset.mem_image] at h
      obtain ⟨p, hp, ds, hds, rfl⟩ := h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
      · exact ih hds d hd

private lemma factorizations_pairwise (k n : ℕ) :
    (n.divisorsAntidiagonal : Set (ℕ × ℕ)).Pairwise fun p q =>
      Disjoint ((factorizations k p.2).image (List.cons p.1))
        ((factorizations k q.2).image (List.cons q.1)) := by
  intro p hp q hq hpq
  apply Finset.disjoint_left.mpr
  intro ds hdp hdq
  obtain ⟨as, ha, rfl⟩ := Finset.mem_image.mp hdp
  obtain ⟨bs, hb, heq⟩ := Finset.mem_image.mp hdq
  have hhead : q.1 = p.1 := (List.cons.inj heq).1
  have htail : bs = as := (List.cons.inj heq).2
  have hsecond : q.2 = p.2 := by
    rw [← factorizations_prod hb, htail, factorizations_prod ha]
  exact hpq (Prod.ext hhead.symm hsecond.symm)

/-- Expanding a finite Dirichlet product gives a sum over its positive ordered factors. -/
theorem list_prod_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n = ∑ ds ∈ factorizations fs.length n,
      (List.zipWith (fun f d => f d) fs ds).prod := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [factorizations, hn]
  | cons f fs ih =>
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      simp only [List.length_cons, factorizations]
      rw [Finset.sum_biUnion (factorizations_pairwise fs.length n)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_image (by intro as _ bs _ h; exact List.cons.inj h |>.2)]
      simp only [List.zipWith_cons_cons, List.prod_cons]
      rw [← Finset.mul_sum, ← ih]

/-- The `2j` factors are `j` truncated Möbius factors, `j-1` unit factors, and one logarithm. -/
def factors (U j : ℕ) : List (ArithmeticFunction ℝ) :=
  List.replicate j (moebiusTrunc U) ++
    List.replicate (j - 1) (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ++
    [ArithmeticFunction.log]

lemma factors_length (U : ℕ) {j : ℕ} (hj : 1 ≤ j) : (factors U j).length = 2 * j := by
  simp only [factors, List.length_append, List.length_replicate, List.length_singleton]
  omega

lemma factors_prod (U j : ℕ) : (factors U j).prod =
    moebiusTrunc U ^ j * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
      ArithmeticFunction.log := by
  simp [factors, List.prod_append, List.prod_replicate, mul_assoc]

/-- A finite `2j`-factor sum, with the cutoff included in the actual Möbius factors. -/
def factorSum (U j n : ℕ) : ℝ :=
  ∑ ds ∈ factorizations (2 * j) n,
    (List.zipWith (fun f d => f d) (factors U j) ds).prod

theorem factorSum_eq (U : ℕ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    factorSum U j n =
      (moebiusTrunc U ^ j * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
        ArithmeticFunction.log) n := by
  rw [← factors_prod, list_prod_apply, factors_length U hj]
  rfl

/-- Heath–Brown's identity as two-, four-, six-, and eight-factor finite sums. -/
theorem identity_factorSum {U n : ℕ} (hn : n ≤ U ^ 4) :
    ArithmeticFunction.vonMangoldt n =
      4 * factorSum U 1 n - 6 * factorSum U 2 n +
        4 * factorSum U 3 n - factorSum U 4 n := by
  simpa only [factorSum_eq U (by decide : 1 ≤ 1), factorSum_eq U (by decide : 1 ≤ 2),
    factorSum_eq U (by decide : 1 ≤ 3), factorSum_eq U (by decide : 1 ≤ 4),
    pow_one, Nat.reduceSub, pow_zero, mul_one] using identity_explicit hn

end Erdos287.HeathBrown
