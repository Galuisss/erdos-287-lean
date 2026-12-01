module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-! The finite Cauchy step over actual dyadic pairs of moduli. -/

@[expose] public section

namespace Erdos287.DIBilinear

open scoped BigOperators

noncomputable def naturalDyadicWindow (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => X ≤ (n : ℝ))

lemma naturalDyadicWindow_mem {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ naturalDyadicWindow X) :
    X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  have h := Finset.mem_filter.mp hn
  exact ⟨h.2, (Nat.cast_le.mpr (Finset.mem_Icc.mp h.1).2).trans (Nat.floor_le (by positivity))⟩

lemma naturalDyadicWindow_card {X : ℝ} (hX : 0 ≤ X) :
    ((naturalDyadicWindow X).card : ℝ) ≤ 2 * X := by
  have hh := Finset.card_filter_le (s := Finset.Icc 1 ⌊2 * X⌋₊) (p := fun n : ℕ => X ≤ (n : ℝ))
  have hc : (Finset.Icc 1 ⌊2 * X⌋₊).card = ⌊2 * X⌋₊ := by simp [Nat.card_Icc]
  rw [hc] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))

noncomputable def dyadicPairWindow (U V : ℝ) : Finset (ℕ × ℕ) :=
  naturalDyadicWindow U ×ˢ naturalDyadicWindow V

lemma dyadicPairWindow_bounds {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) :
    (U ≤ (q.val.1 : ℝ) ∧ (q.val.1 : ℝ) ≤ 2 * U) ∧
      (V ≤ (q.val.2 : ℝ) ∧ (q.val.2 : ℝ) ≤ 2 * V) := by
  have hh := Finset.mem_product.mp q.property
  exact ⟨naturalDyadicWindow_mem hU hh.1, naturalDyadicWindow_mem hV hh.2⟩

lemma dyadicPairWindow_left_gt_one {U V : ℝ} (hU : 1 < U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) : 1 < q.val.1 := by
  have hh := (dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV q).1.1
  exact_mod_cast hU.trans_le hh

lemma dyadicPairWindow_right_pos {U V : ℝ} (hU : 0 ≤ U) (hV : 0 < V)
    (q : dyadicPairWindow U V) : 0 < q.val.2 := by
  have hh := (dyadicPairWindow_bounds hU hV.le q).2.1
  exact_mod_cast hV.trans_le hh

lemma dyadicPairWindow_card {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ((dyadicPairWindow U V).card : ℝ) ≤ 4 * U * V := by
  rw [dyadicPairWindow, Finset.card_product, Nat.cast_mul]
  have hh := mul_le_mul (naturalDyadicWindow_card hU) (naturalDyadicWindow_card hV)
    (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * U)
  convert hh using 1 <;> ring

theorem norm_weighted_sum_le {ι : Type*} [Fintype ι] (d A B : ι → ℝ) (F : ι → ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i, 0 ≤ d i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i, ‖F i‖ ≤ K * Real.sqrt (A i) * Real.sqrt (B i)) :
    ‖∑ i, (d i : ℂ) * F i‖ ≤ K * Real.sqrt (∑ i, d i ^ 2 * A i) * Real.sqrt (∑ i, B i) := by
  calc
    _ ≤ ∑ i, ‖(d i : ℂ) * F i‖ := norm_sum_le _ _
    _ ≤ ∑ i, K * (Real.sqrt (d i ^ 2 * A i) * Real.sqrt (B i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
      have hh := mul_le_mul_of_nonneg_left (hF i) (hd i)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd i)]
      convert hh using 1 <;> ring
    _ = K * ∑ i, Real.sqrt (d i ^ 2 * A i) * Real.sqrt (B i) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => mul_nonneg (sq_nonneg (d i)) (hA i)) hB
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hK

theorem norm_dyadic_pair_sum_le {U V D P Q K : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hK : 0 ≤ K)
    (a b : dyadicPairWindow U V → ℝ) (F : dyadicPairWindow U V → ℂ)
    (ha : ∀ q, 0 ≤ a q) (hb : ∀ q, 0 ≤ b q) (hPa : ∀ q, a q ≤ 2 * P)
    (hF : ∀ q, ‖F q‖ ≤ K * Real.sqrt ((1 + P / (U * V)) * a q) *
      Real.sqrt ((1 + Q / (U * V)) * b q)) :
    ‖∑ q : dyadicPairWindow U V, ((D * Real.sqrt (q.val.1 : ℝ) : ℝ) : ℂ) * F q‖ ≤
      4 * K * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt (∑ q, b q) := by
  let E : ℝ := 1 + P / (U * V)
  let H : ℝ := 1 + Q / (U * V)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let d : dyadicPairWindow U V → ℝ := fun q => D * Real.sqrt (q.val.1 : ℝ)
  let A : dyadicPairWindow U V → ℝ := fun q => E * a q
  let B : dyadicPairWindow U V → ℝ := fun q => H * b q
  have hs := norm_weighted_sum_le d A B F hK (fun q => by dsimp [d]; positivity)
    (fun q => mul_nonneg hE (ha q)) (fun q => mul_nonneg hH (hb q)) hF
  have hterm (q : dyadicPairWindow U V) : d q ^ 2 * A q ≤ 4 * D ^ 2 * U * P * E := by
    change (D * Real.sqrt (q.val.1 : ℝ)) ^ 2 * (E * a q) ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu := (dyadicPairWindow_bounds hU.le hV.le q).1.2
    calc
      _ ≤ D ^ 2 * (2 * U) * (E * (2 * P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg D))
          (mul_le_mul_of_nonneg_left (hPa q) hE) (mul_nonneg hE (ha q)) (by positivity)
      _ = _ := by ring
  have hsum : (∑ q, d q ^ 2 * A q) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E := by
    calc
      _ ≤ ∑ _q : dyadicPairWindow U V, 4 * D ^ 2 * U * P * E := Finset.sum_le_sum (fun q _ => hterm q)
      _ = ((dyadicPairWindow U V).card : ℝ) * (4 * D ^ 2 * U * P * E) := by simp
      _ ≤ (4 * U * V) * (4 * D ^ 2 * U * P * E) :=
        mul_le_mul_of_nonneg_right (dyadicPairWindow_card hU.le hV.le) (by positivity)
      _ = _ := by ring
  have hsumB : (∑ q, B q) = H * ∑ q, b q := (Finset.mul_sum ..).symm
  have hnorm : ‖∑ q, (d q : ℂ) * F q‖ ≤
      K * Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ q, b q) := by
    apply hs.trans
    rw [hsumB]
    gcongr
  have hS : 0 ≤ ∑ q, b q := Finset.sum_nonneg (fun q _ => hb q)
  have heq : Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ q, b q) =
      4 * D * U * Real.sqrt (V * P) * Real.sqrt (E * H) * Real.sqrt (∑ q, b q) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E),
      Real.sq_sqrt (mul_nonneg hH hS), Real.sq_sqrt (mul_pos hV hP).le,
      Real.sq_sqrt (mul_nonneg hE hH), Real.sq_sqrt hS]
    ring
  rw [mul_assoc K, heq] at hnorm
  convert hnorm using 1 <;> dsimp only [d, E, H] <;> ring

end Erdos287.DIBilinear
