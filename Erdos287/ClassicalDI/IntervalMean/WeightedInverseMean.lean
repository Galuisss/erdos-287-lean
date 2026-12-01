import Erdos287.ClassicalDI.IntervalMean.InverseMean
import Erdos287.ClassicalDI.IntervalMean.DegenerateMean
import Erdos287.ClassicalDI.IntervalMean.DivisorMaximum

/-! The complete divisor-weighted inverse-representative initial mean. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem weighted_inverse_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ K)
    (F G : (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) → ℝ)
    {gain M N : ℝ} (hgain : 0 ≤ gain) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ x ∈ inverseIndices S, 0 ≤ F x ∧ 0 ≤ G x)
    (hlen : ∀ x ∈ inverseIndices S, F x ≤ gain * M ∧ G x ≤ gain * N)
    (hrep : ∀ x ∈ inverseIndices S,
      F x ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ) ∧
      G x ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ)) :
    (∑ x ∈ inverseIndices S, (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x) ≤
      gain ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let T : ℝ := divisorMaximum K
  let U : ℝ := divisorMaximum (5 * K ^ 2)
  let W := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ =>
    (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hdivq (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      (((x.1 : ℕ).divisors.card : ℝ)) ≤ T := by
    dsimp only [T]
    exact_mod_cast divisor_card_le_maximum x.1.pos (hhi x.1 (mem_sigma.mp hx).1)
  have hbad (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ degenerateIndices S) :
      W x ≤ (gain ^ 2 * T * M * N) * (((x.1 : ℕ) : ℝ)⁻¹) := by
    have hx' := (mem_filter.mp hx).1
    have hq : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hp := mul_le_mul (hlen x hx').1 (hlen x hx').2 (hF x hx').2 (mul_nonneg hgain hM)
    have hd := div_le_div_of_nonneg_right (hdivq x hx') hq.le
    have hprod := mul_le_mul hd hp (mul_nonneg (hF x hx').1 (hF x hx').2)
      (div_nonneg hT hq.le)
    dsimp only [W]
    convert hprod using 1 <;> simp only [div_eq_mul_inv, pow_two] <;> ring
  have hgood (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ nondegenerateIndices S) :
      W x ≤ (gain ^ 2 * T * (K : ℝ)) * inversePairWeight (inversePair x.2) := by
    have hx' := (mem_filter.mp hx).1
    have hqS := (mem_sigma.mp hx').1
    have hq0 : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hqK : ((x.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hhi x.1 hqS
    have hz := inversePair_nonzero (by have := hlo x.1 hqS; omega : 1 < (x.1 : ℕ)) x.2
    have ha : (0 : ℝ) < (inversePair x.2).1.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.1
    have hb : (0 : ℝ) < (inversePair x.2).2.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.2
    have hp := mul_le_mul (hrep x hx').1 (hrep x hx').2 (hF x hx').2 (by positivity : 0 ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ))
    have hm := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)))
    have he : (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) *
        ((gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ)) *
          (gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ))) =
        gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) := by
      unfold inversePairWeight
      field_simp <;> ring
    rw [he] at hm
    have hm2 : gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) ≤
        (gain ^ 2 * T * (K : ℝ)) * inversePairWeight (inversePair x.2) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold inversePairWeight; positivity)
      gcongr
      exact hdivq x hx'
    have hm1 : W x ≤ gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) := by
      simpa only [W, mul_assoc] using hm
    exact hm1.trans hm2
  have hb := degenerate_inverse_mean S hhi
  have hg := nondegenerate_inverse_mean hK S hlo (fun q hq => (hhi q hq).trans (by omega)) hU
    (fun j hj hjK => by dsimp only [U]; exact_mod_cast divisor_card_le_maximum hj hjK)
  have hs : (∑ x ∈ inverseIndices S, W x) =
      (∑ x ∈ degenerateIndices S, W x) + ∑ x ∈ nondegenerateIndices S, W x := by
    exact (sum_filter_add_sum_filter_not _ (fun x => (inversePair x.2).1 * (inversePair x.2).2 = 1) W).symm
  rw [hs]
  calc
    _ ≤ (gain ^ 2 * T * M * N) * (∑ x ∈ degenerateIndices S, (((x.1 : ℕ) : ℝ)⁻¹)) +
        (gain ^ 2 * T * K) * (∑ x ∈ nondegenerateIndices S, inversePairWeight (inversePair x.2)) := by
      rw [mul_sum, mul_sum]
      exact add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ ≤ (gain ^ 2 * T * M * N) * (2 * (1 + Real.log K)) +
        (gain ^ 2 * T * K) * (4 * U * (1 + Real.log K) ^ 2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hb (by positivity)
      · exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by dsimp only [T, U]; ring

end
end Erdos287.ClassicalDI.IntervalMean
