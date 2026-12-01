import Erdos287.ClassicalDI.TypeI.Gram.NativeBox
import Erdos287.ClassicalDI.TypeI.IntervalCauchy

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem finite_four_exchange {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (B : Finset δ) (Z : α → β → γ → δ → ℝ) :
    (∑ a, ∑ m, ∑ s, ∑ b ∈ B, Z a m s b) = ∑ m, ∑ s, ∑ b ∈ B, ∑ a, Z a m s b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact sum_comm

theorem actualFirstIntervalBlock_native_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
      (firstFixedModulus A e a.val : ℝ) ≤ Fcap) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ‖actualFirstIntervalBlock A e N hN1 f fshort auxBlock d β M twist Y L U R C V‖ ^ 2 ≤
      ((actualAuxCarrier A e N hN1 auxBlock).card : ℝ) * C.card * V.card *
        (2 * ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ)) * (2 : ℝ) ^ auxBlock *
        N ^ (10 * DITail.omega) *
        ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
          nativeBoxCost (g negative b) d R₀ (2 ^ b) (unitRegularSign negative)
            (actualGramFrequency A e (unitRegularSign negative)) M twist Fcap := by
  classical
  intro hN1
  let B := dyadicSlices (Icc 1 ⌊Y⌋₊)
  let E := ActualAux A e N hN1 auxBlock
  let Z (a : E) (k : ZMod (carrierFourierModulus N)) (negative : Bool) (b : ℕ) :=
    actualSignedBlockNorm A e N hN1 (additiveWFTwist f k) d a.val
      (unitRegularSign negative) M twist R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V ^ 2
  let W (negative : Bool) (b : ℕ) := nativeBoxCost (g negative b) d R₀ (2 ^ b)
    (unitRegularSign negative) (actualGramFrequency A e (unitRegularSign negative)) M twist Fcap
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := Threshold.pos_of_quarter_le hx
  have hW (negative : Bool) (b : ℕ) (hb : b ∈ B) : 0 ≤ W negative b :=
    nativeBoxCost_nonneg _ hx0.le (by linarith [(box negative b hb).short_one])
      (by linarith [(box negative b hb).free_one]) _ _ _ _ _ _ _ _
  have hsum (k : ZMod (carrierFourierModulus N)) (negative : Bool) (b : ℕ) (hb : b ∈ B) :
      (∑ a : E, Z a k negative b) ≤ (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) * W negative b := by
    have hsign : |unitRegularSign negative| = 1 := by cases negative <;> norm_num [unitRegularSign]
    exact NativeBox.gamma_gain_M0 A e hN hx h hm auxBlock (g negative b)
      (additiveWFTwist f k) (fun j => by rw [additiveWFTwist_norm]; exact hf j)
      d R₀ (2 ^ b) (unitRegularSign negative) hsign M twist Fcap hM
      R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V (box negative b hb) hFcap
  have hex : (∑ a : E, ∑ k : ZMod (carrierFourierModulus N), carrierFourierWeight N k *
      ∑ negative : Bool, ∑ b ∈ B, Z a k negative b) =
      ∑ k : ZMod (carrierFourierModulus N), carrierFourierWeight N k *
        ∑ negative : Bool, ∑ b ∈ B, ∑ a : E, Z a k negative b := by
    simp only [mul_sum]
    rw [finite_four_exchange]
  have hweighted := sum_le_sum (s := (univ : Finset (ZMod (carrierFourierModulus N))))
    (fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum (s := (univ : Finset Bool)) fun negative _ =>
      sum_le_sum (s := B) fun b hb => hsum k negative b hb) (carrierFourierWeight_nonneg N k))
  have hbudget := mul_le_mul_of_nonneg_right (intervalFourier_cost_M0 hN)
    (show 0 ≤ ∑ negative : Bool, ∑ b ∈ B,
      (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) * W negative b from
        sum_nonneg fun negative _ => sum_nonneg fun b hb => mul_nonneg (by positivity) (hW negative b hb))
  have hweights : (∑ k : ZMod (carrierFourierModulus N), carrierFourierWeight N k *
      ∑ negative : Bool, ∑ b ∈ B, (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) * W negative b) ≤
      N ^ (2 / (10 : ℝ) ^ 18) *
        ∑ negative : Bool, ∑ b ∈ B, (2 : ℝ) ^ auxBlock * N ^ (2 * DITail.omega) * W negative b := by
    simpa only [sum_mul] using hbudget
  have hc := actualFirstIntervalBlock_cauchy_M0 A e hN f fshort hshort auxBlock d hd β
    M twist Y L U R C V hC hβ hLU hU hR
  change _ ≤ ((actualAuxCarrier A e N hN1 auxBlock).card : ℝ) * C.card * V.card *
    N ^ (6 / (10 : ℝ) ^ 18) * (2 * (B.card : ℝ)) *
      ∑ a : E, ∑ k : ZMod (carrierFourierModulus N), carrierFourierWeight N k *
        ∑ negative : Bool, ∑ b ∈ B, Z a k negative b at hc
  rw [hex] at hc
  apply (hc.trans (mul_le_mul_of_nonneg_left (hweighted.trans hweights) (by positivity))).trans_eq
  simp only [← mul_sum]
  rw [show 10 * DITail.omega = (6 / (10 : ℝ) ^ 18) + (2 / (10 : ℝ) ^ 18) + 2 * DITail.omega by
    norm_num [DITail.omega], Real.rpow_add hN0, Real.rpow_add hN0]
  dsimp only [B, W]
  ring

end
end Erdos287.ClassicalDI.TypeI.Gram
