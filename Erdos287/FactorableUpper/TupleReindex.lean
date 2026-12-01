import Erdos287.FactorableUpper.FiniteProducts
import Erdos287.FactorableUpper.RosserSupport

/-! Reindex the genuine finite Rosser coefficient by bounded prime tuples. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Chen.LinearSieve
open scoped Classical

abbrev BoundedPrimeTuple (P : Finset ℕ) (B : ℕ) := Σ j : Fin (B + 1), Fin j.val → P

def tupleList {P : Finset ℕ} {B : ℕ} (t : BoundedPrimeTuple P B) : List ℕ :=
  List.ofFn (fun i => (t.2 i : ℕ))

theorem tupleList_injective (P : Finset ℕ) (B : ℕ) :
    Function.Injective (@tupleList P B) := by
  rintro ⟨⟨j, hj⟩, f⟩ ⟨⟨k, hk⟩, g⟩ h
  have hjk : j = k := by simpa only [tupleList, List.length_ofFn] using congrArg List.length h
  subst k
  have hfg : f = g := by
    have hval : (fun i => (f i : ℕ)) = (fun i => (g i : ℕ)) := List.ofFn_injective h
    funext i
    exact Subtype.ext (congrFun hval i)
  subst g
  rfl

theorem exists_tupleList {P : Finset ℕ} {B : ℕ} (ps : List ℕ) (hlen : ps.length ≤ B)
    (hmem : ∀ p ∈ ps, p ∈ P) : ∃ t : BoundedPrimeTuple P B, tupleList t = ps := by
  let f (i : Fin ps.length) : P := ⟨ps.get i, hmem _ (List.get_mem _ _)⟩
  refine ⟨⟨⟨ps.length, by omega⟩, f⟩, ?_⟩
  exact List.ofFn_get ps

theorem sum_rosserTerms_eq_boundedTuples (P : Finset ℕ) (z : ℕ) (upper : Bool)
    (D : ℝ) (B : ℕ) (hlen : ∀ ps ∈ rosserTerms P z upper D, ps.length ≤ B)
    (f : List ℕ → ℂ) :
    (∑ ps ∈ (rosserTerms P z upper D).toFinset, f ps) =
      ∑ t : BoundedPrimeTuple P B,
        if tupleList t ∈ rosserTerms P z upper D then f (tupleList t) else 0 := by
  symm
  rw [← sum_filter]
  apply sum_bij (fun t _ => tupleList t)
  · intro t ht
    exact List.mem_toFinset.mpr (mem_filter.mp ht).2
  · intro t ht u hu htu
    exact tupleList_injective P B htu
  · intro ps hps
    have hm := List.mem_toFinset.mp hps
    obtain ⟨t, ht⟩ := exists_tupleList ps (hlen ps hm)
      (fun p hp => (mem_rosserTerms_factors P z upper D hm p hp).1)
    exact ⟨t, by simp [ht, hm], ht⟩
  · intro t ht
    rfl

def rosserArithmeticCoefficient (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ) :
    ArithmeticFunction ℂ :=
  ∑ ps ∈ (rosserTerms P z upper D).toFinset, (-1 : ℂ) ^ ps.length • pointMass ps.prod

theorem rosserArithmeticCoefficient_apply (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (upper : Bool) (D : ℝ) (n : ℕ) :
    rosserArithmeticCoefficient P z upper D n = (rosserCoefficient P z upper D n : ℂ) := by
  rw [rosserArithmeticCoefficient, arithmetic_sum_apply, rosserCoefficient_eq_sum P hP]
  push_cast
  apply sum_congr rfl
  intro ps hps
  have hprod : ps.prod ≠ 0 := ne_of_gt (List.prod_pos (fun p hp =>
    (hP p (mem_rosserTerms_factors P z upper D (List.mem_toFinset.mp hps) p hp).1).pos))
  simp only [ArithmeticFunction.smul_map, smul_eq_mul, pointMass_apply]
  by_cases heq : ps.prod = n
  · rw [if_pos heq, if_pos ⟨heq.symm, hprod⟩, mul_one]
    simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  · rw [if_neg heq, if_neg (fun h => heq h.1.symm), mul_zero]
    exact Complex.ofReal_zero.symm

theorem rosserArithmeticCoefficient_tuple_apply (P : Finset ℕ) (z : ℕ) (upper : Bool)
    (D : ℝ) (B : ℕ) (hlen : ∀ ps ∈ rosserTerms P z upper D, ps.length ≤ B) (n : ℕ) :
    rosserArithmeticCoefficient P z upper D n =
      ∑ t : BoundedPrimeTuple P B,
        if tupleList t ∈ rosserTerms P z upper D then
          (-1 : ℂ) ^ t.1.val * pointMass (∏ i, (t.2 i : ℕ)) n else 0 := by
  rw [rosserArithmeticCoefficient, arithmetic_sum_apply,
    sum_rosserTerms_eq_boundedTuples P z upper D B hlen]
  apply sum_congr rfl
  intro t ht
  simp only [ArithmeticFunction.smul_map, smul_eq_mul, tupleList, List.length_ofFn, List.prod_ofFn]
  congr 3

end

end Erdos287.FactorableUpper
