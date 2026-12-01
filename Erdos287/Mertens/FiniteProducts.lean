import Erdos287.Mertens
import Erdos287.EulerFactors

/-! The finite local correction between the ordinary and dimension-one sieve products. -/

namespace Erdos287.Mertens

noncomputable section

open Finset Real

def primeIntervalProduct (u z : ℕ) : ℝ :=
  ∏ p ∈ (Ioc u z).filter Nat.Prime, (1 - (1 : ℝ) / p)

def sieveIntervalProduct (u z : ℕ) : ℝ :=
  ∏ p ∈ (Ioc u z).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))

def intervalCorrection (u z : ℕ) : ℝ :=
  ∏ p ∈ (Ioc u z).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)

lemma product_defect_le_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ S, (1 - f i) ∧ (∏ i ∈ S, (1 - f i)) ≤ 1 ∧
      1 - (∏ i ∈ S, (1 - f i)) ≤ ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨hfa, hfa'⟩ := hf a (mem_insert_self a S)
    obtain ⟨hP, hP', hsum⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    rw [prod_insert ha, sum_insert ha]
    exact ⟨mul_nonneg (by linarith) hP,
      (mul_le_mul_of_nonneg_right (by linarith : 1 - f a ≤ 1) hP).trans
        (by simpa using hP'), by nlinarith⟩

theorem intervalCorrection_bounds {u z : ℕ} (hu : 2 ≤ u) :
    0 ≤ intervalCorrection u z ∧ intervalCorrection u z ≤ 1 ∧
      1 - intervalCorrection u z ≤ 4 / (u : ℝ) := by
  have hlocal : ∀ p ∈ (Ioc u z).filter Nat.Prime,
      0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ∧
        (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp
    have hpu := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)).mpr
      nlinarith
  obtain ⟨h0, h1, hsum⟩ := product_defect_le_sum _ _ hlocal
  refine ⟨h0, h1, hsum.trans ?_⟩
  calc
    _ ≤ ∑ p ∈ (Ioc u z).filter Nat.Prime, 4 / (p : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hpu := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)
        (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)).mpr
      nlinarith
    _ = 4 * ∑ p ∈ (Ioc u z).filter Nat.Prime, 1 / (p : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ 4 * (1 / (u : ℝ)) := mul_le_mul_of_nonneg_left
      (EulerFactors.sum_large_reciprocal_squares u (by omega) _
        (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)) (by norm_num)
    _ = _ := by ring

theorem primeProduct_split {u z : ℕ} (huz : u ≤ z) :
    primeProduct (u : ℝ) * primeIntervalProduct u z = primeProduct (z : ℝ) := by
  simp only [primeProduct, primeIntervalProduct, Nat.floor_natCast, prod_filter]
  exact prod_Ioc_consecutive (fun p : ℕ => if p.Prime then (1 - (1 : ℝ) / p) else 1)
    (Nat.zero_le u) huz

theorem sieveIntervalProduct_eq {u z : ℕ} (hu : 2 ≤ u) :
    sieveIntervalProduct u z = primeIntervalProduct u z * intervalCorrection u z := by
  rw [sieveIntervalProduct, primeIntervalProduct, intervalCorrection, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpu := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  <;> ring

theorem twoStageProduct_eq {u z : ℕ} (hu : 2 ≤ u) (huz : u ≤ z) :
    primeProduct (u : ℝ) * sieveIntervalProduct u z =
      primeProduct (z : ℝ) * intervalCorrection u z := by
  rw [sieveIntervalProduct_eq hu, ← mul_assoc, primeProduct_split huz]

theorem normalized_twoStageProduct_error {u z : ℕ} (hu : 2 ≤ u) (huz : u ≤ z)
    (hzlog : 20 ≤ log (z : ℝ)) :
    |exp eulerMascheroniConstant * log (z : ℝ) *
        (primeProduct (u : ℝ) * sieveIntervalProduct u z) - 1| ≤
      40 / log (z : ℝ) + 4 / (u : ℝ) := by
  have hz : (2 : ℝ) ≤ z := by exact_mod_cast (hu.trans huz)
  obtain ⟨hC0, hC1, hC⟩ := intervalCorrection_bounds (z := z) hu
  have hM := normalized_primeProduct_error hz hzlog
  rw [twoStageProduct_eq hu huz]
  calc
    _ = |(exp eulerMascheroniConstant * log (z : ℝ) * primeProduct (z : ℝ) - 1) *
          intervalCorrection u z + (intervalCorrection u z - 1)| := by congr 1; ring
    _ ≤ |exp eulerMascheroniConstant * log (z : ℝ) * primeProduct (z : ℝ) - 1| *
          |intervalCorrection u z| + |intervalCorrection u z - 1| := by
      simpa only [abs_mul] using abs_add_le
        ((exp eulerMascheroniConstant * log (z : ℝ) * primeProduct (z : ℝ) - 1) *
          intervalCorrection u z) (intervalCorrection u z - 1)
    _ ≤ 40 / log (z : ℝ) + 4 / (u : ℝ) := by
      rw [abs_of_nonneg hC0, abs_of_nonpos (by linarith : intervalCorrection u z - 1 ≤ 0)]
      have hmul := mul_le_mul_of_nonneg_left hC1
        (abs_nonneg (exp eulerMascheroniConstant * log (z : ℝ) * primeProduct (z : ℝ) - 1))
      nlinarith

end

end Erdos287.Mertens
