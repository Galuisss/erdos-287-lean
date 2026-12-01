import Erdos287.RootDistributionReduction.ActualTypeIVeryLong
import Erdos287.RootDistributionReduction.Endpoints

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def typeIWFCarrier (N : ℝ) : Finset ℕ := Icc 1 ⌊N ^ (27 / 50 : ℝ)⌋₊

theorem typeIWFCarrier_bounds {N : ℝ} (hN : 0 < N) {r : ℕ} (hr : r ∈ typeIWFCarrier N) :
    0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ) := by
  have hh := mem_Icc.mp hr
  exact ⟨hh.1, (show (r : ℝ) ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊ by exact_mod_cast hh.2).trans
    (Nat.floor_le (Real.rpow_nonneg hN.le _))⟩

def actualTypeIWindowRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (a L R : ℕ) : ℂ :=
  actualTypeIRow A e N hN f (typeIWFCarrier N) (Ico (2 ^ a) (2 ^ (a + 1)))
    (fun v ↦ (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff block) j box
      (hbBoxOuterSelection σ block j box)) a v : ℂ)) σ block j box
        1 (A.primeForm (e (.inl 0)) R) (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)

theorem actualTypeIWindowRow_veryLong_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (a L R : ℕ)
    (hRN : (R : ℝ) ≤ 10 * N)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R))
    (hI : hbBoxTypeI σ block j box) (hVeryLong : hbBoxVeryLong N σ block j box) :
    ‖actualTypeIWindowRow A e N hN f σ block j box a L R‖ ≤ N ^ (97 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hB : 0 < A.primeForm (e (.inl 0)) R :=
    lt_of_le_of_lt (Nat.zero_le R) (primeForm_gt_variable A (e (.inl 0)) R)
  have hV : ∀ v ∈ Ico (2 ^ a) (2 ^ (a + 1)), 0 < v :=
    fun v hv ↦ (Nat.two_pow_pos a).trans_le (mem_Ico.mp hv).1
  have hY := primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hRN
  exact actualTypeIRow_veryLong_window_bound_M26 A e hD hN f hf (typeIWFCarrier N) _
    (fun r hr ↦ typeIWFCarrier_bounds hN0 hr) hV hB hRN (le_refl _) hj hj4 box hbox hI hVeryLong
      a 1 (A.primeForm (e (.inl 0)) R) (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (le_refl _) hY hY

theorem actualTypeIWindowRow_veryLong_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (a L R : ℕ)
    (hRN : (R : ℝ) ≤ 10 * N) (hwindow : N / 1000 ≤ (R : ℝ) - L)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length
      (A.primeForm (e (.inl 0)) R))
    (hI : hbBoxTypeI σ block j box) (hVeryLong : hbBoxVeryLong N σ block j box) :
    ‖actualTypeIWindowRow A e N hN f σ block j box a L R‖ ≤
      (1 / 1000000 : ℝ) * pairReference A N L R :=
  (actualTypeIWindowRow_veryLong_M26 A e hD hN f hf hj hj4 box a L R hRN hbox hI hVeryLong).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow (by norm_num : (97 / 100 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))

end

end Erdos287.PairPrimeMoment
