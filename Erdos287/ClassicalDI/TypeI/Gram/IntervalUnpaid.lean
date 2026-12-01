import Erdos287.ClassicalDI.TypeI.Gram.IntervalNative
import Erdos287.ClassicalDI.TypeI.Gram.BoxModels

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actualFirstIntervalBlock_unpaid_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ ρ m : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (h : Payment.TypeIRegion θ ξ ρ m) (hm : m ≤ θ + ξ + 1 / 100)
    (f fshort : ArithmeticFunction ℂ)
    (hf : ∀ k, ‖f k‖ ≤ (k.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hshort : ∀ k, ‖fshort k‖ ≤ (k.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (auxBlock d R₀ : ℕ) (hd : 0 < d) (β : ℕ → ℂ) (M twist Y Fcap : ℝ) (hM : 0 < M)
    (L U : ℕ → ℕ) (R C V : Finset ℕ)
    (hC : ∀ c ∈ C, 0 < c ∧ ((d * c : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hβ : ∀ v ∈ V, ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18))
    (hLU : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      L a.val ≤ U a.val)
    (hU : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      (U a.val : ℝ) ≤ N ^ (3 : ℕ))
    (hR : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (g : Bool → ℕ → FixedScales x θ ξ ρ m)
    (box : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) →
      NativeBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock
        (g negative b) d R₀ (2 ^ b) (unitRegularSign negative)
        R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V)
    (hFcap : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      (firstFixedModulus A e a.val : ℝ) ≤ Fcap)
    (C₀ D₀ Lg Lq : ℝ) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hLq : 0 ≤ Lq)
    (hCg : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) → (g negative b).C = C₀)
    (hDg : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) → (g negative b).D = D₀)
    (hCc : (C.card : ℝ) ≤ 2 * C₀) (hVc : (V.card : ℝ) ≤ 2 * D₀)
    (hQ : (2 : ℝ) ^ auxBlock ≤ Lq * x ^ θ)
    (hMeq : M = x ^ m)
    (lengths : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) →
      BoxLengths (g negative b) d R₀ (2 ^ b) Fcap Lg) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ‖actualFirstIntervalBlock A e N hN1 f fshort auxBlock d β M twist Y L U R C V‖ ≤
      4 * ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ) * N ^ (5 * DITail.omega) * Lq * x *
        (Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ)) * Real.sqrt (nativeNumericalCost x) *
        ((2 * Lg ^ (4 : ℕ)) * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := Threshold.pos_of_quarter_le hx
  let B := dyadicSlices (Icc 1 ⌊Y⌋₊)
  let Q : ℝ := 2 ^ auxBlock
  let E := Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ)
  let S := (2 * Lg ^ (4 : ℕ)) * ∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i
  let W (negative : Bool) (b : ℕ) := nativeBoxCost (g negative b) d R₀ (2 ^ b)
    (unitRegularSign negative) (actualGramFrequency A e (unitRegularSign negative)) M twist Fcap
  let P := Lq ^ 2 * x ^ 2 * E ^ 2 * nativeNumericalCost x * S ^ 2
  have hNum : 0 ≤ nativeNumericalCost x := by
    unfold nativeNumericalCost
    positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hW (negative : Bool) (b : ℕ) (hb : b ∈ B) : 0 ≤ W negative b :=
    nativeBoxCost_nonneg _ hx0.le (by linarith [(box negative b hb).short_one])
      (by linarith [(box negative b hb).free_one]) _ _ _ _ _ _ _ _
  have hpoint (negative : Bool) (b : ℕ) (hb : b ∈ B) :
      Q ^ 2 * C₀ * D₀ * W negative b ≤ P := by
    have hW0 := hW negative b hb
    have hp := (box negative b hb).normalized_cost_unpaid A e hN1 auxBlock (g negative b)
      d R₀ (2 ^ b) (unitRegularSign negative) R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V hx h
      Fcap Lg twist (lengths negative b hb)
    rw [hCg negative b hb, hDg negative b hb, ← hMeq] at hp
    change (x ^ θ) ^ 2 * C₀ * D₀ / x ^ 2 * W negative b ≤ E ^ 2 * nativeNumericalCost x * S ^ 2 at hp
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg x)
    have hp'' : (x ^ θ) ^ 2 * C₀ * D₀ * W negative b ≤
        x ^ 2 * E ^ 2 * nativeNumericalCost x * S ^ 2 := by
      convert hp' using 1 <;> field_simp <;> ring
    have hq2 : Q ^ 2 ≤ Lq ^ 2 * (x ^ θ) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hQ 2
    calc
      _ ≤ Lq ^ 2 * ((x ^ θ) ^ 2 * C₀ * D₀ * W negative b) := by
        have hh := mul_le_mul_of_nonneg_right hq2 (show 0 ≤ C₀ * D₀ * W negative b by positivity)
        convert hh using 1 <;> ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hp'' (sq_nonneg Lq)
        convert hh using 1 <;> simp only [P] <;> ring
  have hsum : (∑ negative : Bool, ∑ b ∈ B, Q ^ 2 * C₀ * D₀ * W negative b) ≤ 2 * (B.card : ℝ) * P := by
    have hh := sum_le_sum (s := (univ : Finset Bool)) fun negative _ =>
      sum_le_sum (s := B) fun b hb => hpoint negative b hb
    simpa only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using hh
  have hc := actualFirstIntervalBlock_native_M0 A e hN hx h hm f fshort hf hshort
    auxBlock d R₀ hd β M twist Y Fcap hM L U R C V hC hβ hLU hU hR g box hFcap
  let T := ∑ negative : Bool, ∑ b ∈ B, W negative b
  have hT : 0 ≤ T := sum_nonneg fun negative _ => sum_nonneg fun b hb => hW negative b hb
  change _ ≤ ((actualAuxCarrier A e N hN1 auxBlock).card : ℝ) * C.card * V.card *
    (2 * (B.card : ℝ)) * Q * N ^ (10 * DITail.omega) * T at hc
  have hcount : ((actualAuxCarrier A e N hN1 auxBlock).card : ℝ) * C.card * V.card ≤
      Q * (2 * C₀) * (2 * D₀) := by
    exact mul_le_mul (mul_le_mul (actualAuxCarrier_card_le A e hN1 auxBlock) hCc
      (Nat.cast_nonneg _) (by dsimp only [Q]; positivity)) hVc (Nat.cast_nonneg _) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hcount (show 0 ≤ (2 * (B.card : ℝ)) * Q * N ^ (10 * DITail.omega) * T by
    dsimp only [Q]; positivity)
  have h2 : ‖actualFirstIntervalBlock A e N hN1 f fshort auxBlock d β M twist Y L U R C V‖ ^ 2 ≤
      8 * (B.card : ℝ) * N ^ (10 * DITail.omega) *
        (∑ negative : Bool, ∑ b ∈ B, Q ^ 2 * C₀ * D₀ * W negative b) := by
    apply hc.trans
    convert h1 using 1 <;> simp only [← mul_sum, T] <;> ring
  have h3 := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 8 * (B.card : ℝ) * N ^ (10 * DITail.omega) by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (h2.trans h3).trans_eq
  change _ = (4 * (B.card : ℝ) * N ^ (5 * DITail.omega) * Lq * x * E *
    Real.sqrt (nativeNumericalCost x) * S) ^ 2
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hNum, ← Real.rpow_mul_natCast hN0.le]
  dsimp only [P]
  norm_num only [Nat.cast_ofNat]
  rw [show 5 * DITail.omega * (2 : ℝ) = 10 * DITail.omega by ring]
  ring

end
end Erdos287.ClassicalDI.TypeI.Gram
