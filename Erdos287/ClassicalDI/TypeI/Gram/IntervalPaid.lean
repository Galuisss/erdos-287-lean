import Erdos287.ClassicalDI.TypeI.Gram.IntervalUnpaid
import Erdos287.ClassicalDI.TypeI.Gram.IntervalCost
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Counts

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Finset Set MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option backward.isDefEq.respectTransparency false

theorem actualFirstIntervalBlock_paid_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
    (C₀ D₀ : ℝ) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀)
    (hCg : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) → (g negative b).C = C₀)
    (hDg : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) → (g negative b).D = D₀)
    (hCc : (C.card : ℝ) ≤ 2 * C₀) (hVc : (V.card : ℝ) ≤ 2 * D₀)
    (hQ : (2 : ℝ) ^ auxBlock ≤ gramLengthCost x * x ^ θ)
    (hMeq : M = x ^ m)
    (lengths : ∀ negative b, b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊) →
      BoxLengths (g negative b) d R₀ (2 ^ b) Fcap (gramLengthCost x))
    (hNx : N ≤ x) (hY : (⌊Y⌋₊ : ℝ) ≤ x ^ (2 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) *
      ‖actualFirstIntervalBlock A e N hN1 f fshort auxBlock d β M twist Y L U R C V‖ ≤
      x * (1 + |twist|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
  classical
  intro hN1
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hN0 := Threshold.pos_of_quarter_le hN
  have hB : ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ) ≤ x ^ DITail.omega :=
    dyadicSlices_Icc_card_budget_M26 (Threshold.legacy_quarter_le hx) hY
  have hc := actualFirstIntervalBlock_unpaid_M0 A e hN hx h hm f fshort hf hshort
    auxBlock d R₀ hd β M twist Y Fcap hM L U R C V hC hβ hLU hU hR g box hFcap
    C₀ D₀ (gramLengthCost x) (gramLengthCost x) hC₀ hD₀
    (zero_le_one.trans (gramLengthCost_one_le hx1)) hCg hDg hCc hVc hQ hMeq lengths
  have hmul := mul_le_mul_of_nonneg_left hc
    (Real.rpow_nonneg hx0.le (37 * typeISmoothingExponent + 10 * DITail.omega))
  apply hmul.trans
  have hp := mul_le_mul_of_nonneg_left (interval_common_five_payment hx hN0.le hNx
    (Nat.cast_nonneg _) hB h) (show 0 ≤ x * (1 + |twist|) ^ (16 : ℕ) by positivity)
  convert hp using 1 <;> unfold intervalNumericalCoefficient <;> ring

end
end Erdos287.ClassicalDI.TypeI.Gram
