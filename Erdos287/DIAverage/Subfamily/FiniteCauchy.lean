module

public import Erdos287.DIBilinear.DyadicCauchy

/-! The finite two-column modulus Cauchy bound restricted to an actual subfamily. -/

@[expose] public section

namespace Erdos287.DIAverage

open DIBilinear

theorem norm_dyadic_subfamily_sum_le {U V D P Q K : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hK : 0 ≤ K)
    (S : Finset (dyadicPairWindow U V)) (a b : S → ℝ) (F : S → ℂ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hPa : ∀ p, a p ≤ 2 * P)
    (hF : ∀ p, ‖F p‖ ≤ K * Real.sqrt ((1 + P / (U * V)) * a p) *
      Real.sqrt ((1 + Q / (U * V)) * b p)) :
    ‖∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) * F p‖ ≤
      4 * K * D * U * Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
        Real.sqrt (∑ p : S, b p) := by
  let E : ℝ := 1 + P / (U * V)
  let H : ℝ := 1 + Q / (U * V)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let d : S → ℝ := fun p => D * Real.sqrt (p.val.val.1 : ℝ)
  let A : S → ℝ := fun p => E * a p
  let B : S → ℝ := fun p => H * b p
  have hs := norm_weighted_sum_le d A B F hK (fun p => by dsimp [d]; positivity)
    (fun p => mul_nonneg hE (ha p)) (fun p => mul_nonneg hH (hb p)) hF
  have hterm (p : S) : d p ^ 2 * A p ≤ 4 * D ^ 2 * U * P * E := by
    change (D * Real.sqrt (p.val.val.1 : ℝ)) ^ 2 * (E * a p) ≤ _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu := (dyadicPairWindow_bounds hU.le hV.le p.val).1.2
    calc
      _ ≤ D ^ 2 * (2 * U) * (E * (2 * P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg D))
          (mul_le_mul_of_nonneg_left (hPa p) hE) (mul_nonneg hE (ha p)) (by positivity)
      _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ 4 * U * V := by
    have hh := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (Finset.subset_univ S))
    simp only [Finset.card_univ, Fintype.card_coe] at hh
    exact hh.trans (dyadicPairWindow_card hU.le hV.le)
  have hsum : (∑ p, d p ^ 2 * A p) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E := by
    calc
      _ ≤ ∑ _p : S, 4 * D ^ 2 * U * P * E := Finset.sum_le_sum (fun p _ => hterm p)
      _ = (S.card : ℝ) * (4 * D ^ 2 * U * P * E) := by simp
      _ ≤ (4 * U * V) * (4 * D ^ 2 * U * P * E) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hsumB : (∑ p, B p) = H * ∑ p, b p := (Finset.mul_sum ..).symm
  have hnorm : ‖∑ p, (d p : ℂ) * F p‖ ≤
      K * Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ p, b p) := by
    apply hs.trans
    rw [hsumB]
    gcongr
  have hS : 0 ≤ ∑ p, b p := Finset.sum_nonneg (fun p _ => hb p)
  have heq : Real.sqrt (16 * D ^ 2 * U ^ 2 * V * P * E) * Real.sqrt (H * ∑ p, b p) =
      4 * D * U * Real.sqrt (V * P) * Real.sqrt (E * H) * Real.sqrt (∑ p, b p) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 16 * D ^ 2 * U ^ 2 * V * P * E),
      Real.sq_sqrt (mul_nonneg hH hS), Real.sq_sqrt (mul_pos hV hP).le,
      Real.sq_sqrt (mul_nonneg hE hH), Real.sq_sqrt hS]
    ring
  rw [mul_assoc K, heq] at hnorm
  convert hnorm using 1 <;> dsimp only [d, E, H] <;> ring

end Erdos287.DIAverage
