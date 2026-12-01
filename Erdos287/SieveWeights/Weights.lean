/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: affine forms, arbitrary finite windows and test functions;
interfaces for the project's zero-, single- and pair-prime moments.
-/
import Erdos287.SieveWeights.PrimeGapsTheory.Sieve.Common.Expansion
import Erdos287.SieveWeights.PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic
import Erdos287.PrimeMoments

/-! Finite Maynard square weights for the forms `aᵢ n + 1`. The finite identity is the
common algebraic core of PrimeGapsLib's `S1/Expansion` and `S2m/MainCRT`. -/

open scoped BigOperators Finset

namespace Erdos287.MaynardSieve

variable {k : ℕ}

/-- The prime-producing affine forms, with independent natural slopes. -/
def affineForm (a : Fin k → ℕ) (i : Fin k) (n : ℕ) : ℕ := a i * n + 1

@[simp] theorem affineForm_pos (a : Fin k → ℕ) (i : Fin k) (n : ℕ) :
    0 < affineForm a i n := by unfold affineForm; omega

/-- The original divisor-finset definition of the Maynard square weight, for affine forms. -/
noncomputable def weight (a : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ Fintype.piFinset (fun i => (affineForm a i n).divisors), lam d) ^ 2

/-- The finite inner divisor sum over the complete support of `λ`. -/
noncomputable def divisorSum (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ lam.support with (∀ i, d i ∣ affineForm a i n), lam d

/-- Maynard's square divisor weight. -/
noncomputable def squareWeight (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) : ℝ :=
  (divisorSum a lam n) ^ 2

/-- The complete divisor-finset weight is the square of the supported divisor sum. -/
theorem weight_eq_squareWeight (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) :
    weight a lam n = squareWeight a lam n := by
  classical
  unfold weight squareWeight divisorSum
  congr 1
  have hmem : ∀ d : Fin k → ℕ,
      d ∈ Fintype.piFinset (fun i => (affineForm a i n).divisors) ↔
        ∀ i, d i ∣ affineForm a i n := fun d => by
    rw [Fintype.mem_piFinset]
    exact ⟨fun hd i => (Nat.mem_divisors.mp (hd i)).1,
      fun hd i => Nat.mem_divisors.mpr ⟨hd i, (affineForm_pos a i n).ne'⟩⟩
  have hLHS : (∑ d ∈ Fintype.piFinset (fun i => (affineForm a i n).divisors), lam d) =
      ∑ d ∈ Fintype.piFinset (fun i => (affineForm a i n).divisors)
        with d ∈ lam.support, lam d :=
    (Finset.sum_filter_of_ne (fun d _ hne => Finsupp.mem_support_iff.mpr hne)).symm
  rw [hLHS]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hpi, hsup⟩ => ⟨hsup, (hmem d).mp hpi⟩,
    fun ⟨hsup, hP⟩ => ⟨(hmem d).mpr hP, hsup⟩⟩

theorem squareWeight_nonneg (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) :
    0 ≤ squareWeight a lam n := sq_nonneg _

/-- The weighted count left after expanding a support pair `(d,e)`. -/
noncomputable def pairSum (a : Fin k → ℕ) (T : Finset ℕ) (P : ℕ → Prop)
    (f : ℕ → ℝ) (d e : Fin k → ℕ) : ℝ := by
  classical
  exact ∑ n ∈ T, if P n ∧ ∀ i, Nat.lcm (d i) (e i) ∣ affineForm a i n then f n else 0

/-- The unweighted simultaneous divisibility count. -/
noncomputable def pairCount (a : Fin k → ℕ) (T : Finset ℕ) (P : ℕ → Prop)
    (d e : Fin k → ℕ) : ℕ := by
  classical
  exact #{n ∈ T | P n ∧ ∀ i, Nat.lcm (d i) (e i) ∣ affineForm a i n}

/-- An empty system of local divisibility conditions contributes zero. -/
theorem pairCount_eq_zero (a : Fin k → ℕ) (T : Finset ℕ) (P : ℕ → Prop)
    (d e : Fin k → ℕ)
    (h : ∀ n ∈ T, ¬(P n ∧ ∀ i, Nat.lcm (d i) (e i) ∣ affineForm a i n)) :
    pairCount a T P d e = 0 := by
  classical
  unfold pairCount
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)

theorem pairSum_one (a : Fin k → ℕ) (T : Finset ℕ) (P : ℕ → Prop)
    (d e : Fin k → ℕ) : pairSum a T P (fun _ => 1) d e = pairCount a T P d e := by
  classical
  unfold pairSum pairCount
  exact Finset.sum_boole _ _

open Classical in
/-- Exact finite square expansion, including any prime-indicator test function. -/
theorem sum_squareWeight (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ)
    (T : Finset ℕ) (P : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ n ∈ T, if P n then f n * squareWeight a lam n else 0) =
      ∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e * pairSum a T P f d e := by
  classical
  simpa only [squareWeight, divisorSum, pairSum] using
    PrimeGaps.Expansion.sum_ite_mul_sq T P f
    (fun n d => ∀ i, d i ∣ affineForm a i n)
    (fun n d e => ⟨fun h i => Nat.lcm_dvd (h.1 i) (h.2 i),
      fun h => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i),
        fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩) lam.support lam

/-- The zero-prime sum is a double sum of exact residue counts. -/
theorem sum_squareWeight_eq_counts (a : Fin k → ℕ) (lam : (Fin k → ℕ) →₀ ℝ)
    (T : Finset ℕ) :
    (∑ n ∈ T, squareWeight a lam n) =
      ∑ d ∈ lam.support, ∑ e ∈ lam.support,
        lam d * lam e * (pairCount a T (fun _ => True) d e : ℝ) := by
  classical
  simpa only [ite_true, one_mul, pairSum_one] using
    sum_squareWeight a lam T (fun _ => True) (fun _ => 1)

end Erdos287.MaynardSieve

namespace Erdos287.IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

/-- Slopes of the template's actual prime forms. -/
def primeSlopes : Fin k → ℕ := fun i => A.modulus / A.point i

theorem primeSlopes_pos (i : Fin k) : 0 < A.primeSlopes i :=
  Nat.div_pos (Nat.le_of_dvd A.modulus_pos (A.point_dvd_modulus i)) (A.positive i)

@[simp] theorem affineForm_primeSlopes (i : Fin k) (n : ℕ) :
    MaynardSieve.affineForm A.primeSlopes i n = A.primeForm i n := rfl

/-- The complete finite Maynard square weight for this integer template. -/
noncomputable def maynardWeight (lam : (Fin k → ℕ) →₀ ℝ) : ℕ → ℝ :=
  MaynardSieve.squareWeight A.primeSlopes lam

theorem maynardWeight_nonneg (lam : (Fin k → ℕ) →₀ ℝ) (n : ℕ) :
    0 ≤ A.maynardWeight lam n := MaynardSieve.squareWeight_nonneg _ _ _

/-- Exact single-prime expansion for `IntegerTemplate.singlePrimeMoment`. -/
theorem singlePrimeMoment_maynardWeight (lam : (Fin k → ℕ) →₀ ℝ)
    (T : Finset ℕ) (i : Fin k) :
    A.singlePrimeMoment T (A.maynardWeight lam) i =
      ∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e *
        MaynardSieve.pairSum A.primeSlopes T (fun _ => True) (A.primeIndicator i) d e := by
  classical
  simpa only [singlePrimeMoment, maynardWeight, ite_true, mul_comm] using
    MaynardSieve.sum_squareWeight A.primeSlopes lam T (fun _ => True) (A.primeIndicator i)

/-- Exact two-prime expansion for `IntegerTemplate.pairPrimeMoment`. -/
theorem pairPrimeMoment_maynardWeight (lam : (Fin k → ℕ) →₀ ℝ)
    (T : Finset ℕ) (i j : Fin k) :
    A.pairPrimeMoment T (A.maynardWeight lam) i j =
      ∑ d ∈ lam.support, ∑ e ∈ lam.support, lam d * lam e *
        MaynardSieve.pairSum A.primeSlopes T (fun _ => True)
          (fun n => A.primeIndicator i n * A.primeIndicator j n) d e := by
  classical
  simpa only [pairPrimeMoment, maynardWeight, ite_true, mul_comm] using
    MaynardSieve.sum_squareWeight A.primeSlopes lam T (fun _ => True)
      (fun n => A.primeIndicator i n * A.primeIndicator j n)

end Erdos287.IntegerTemplate
